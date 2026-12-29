"""Fit FetchPush models for progress and the outcome of braking or continuing."""

import argparse
import numpy as np
from fetch_physics import OUT, N, SCENES, LO, HI, CUT, TOL, SPLIT, SEED
from frontier import law, joint


def features():
    return (SCENES - LO) / (HI - LO) * 2 - 1


def kernel(beta=0.0, weights=None, task="normal"):
    f = np.load(OUT / f"fetch-{N}.npz")
    assert np.array_equal(f["X"], SCENES)
    first = (f["mid"][:, :, 0] >= CUT).astype(int)
    succ = (f["dist"] < TOL).astype(float)
    if task == "reverse":
        succ = succ[:, :, ::-1]
    w = (
        np.exp(float(beta) * np.linspace(-1.0, 1.0, 9))
        if weights is None
        else np.asarray(weights, dtype=float)
    )
    w = w / w.sum()
    prob1 = (np.eye(2)[first] * w[None, :, None]).sum(1)
    hits = np.einsum("nko,nka,k->noa", np.eye(2)[first], succ, w)
    if prob1.min() < 1.0e-12:
        raise ValueError("Never observed early bit")
    ans = np.stack([prob1[:, :, None] - hits, hits], axis=3)
    assert np.max(np.abs(ans.sum((1, 3)) - 1)) < 1.0e-9
    return ans


def supervisor(name="correct"):
    fixed = {"correct": (0.8, 0.2), "flat": (0.5, 0.5), "wrong": (0.2, 0.8), "det": (1.0, 0.0)}
    if name == "varied":
        r = features()[:, 2:3]
        return np.array([0.74, 0.26]) + r * 0.2
    return np.tile(fixed[name], (N, 1))


def draw_obs(k, pi, ids, n, rng):
    p = joint(k[ids], pi[ids])
    idx = (np.cumsum(p, axis=1)[:, None, :] < rng.random((len(p), n, 1))).sum(-1)
    return idx // 4, idx // 2 % 2, idx % 2


def rows(logits):
    prob = 1 / (1 + np.exp(-np.clip(logits, -50, 50)))
    k = law(prob[:, 0], prob[:, 1:5].reshape(-1, 2, 2))
    return k, prob[:, 5:7]


def fit(k, pi, train, seed, model="mlp", iters=450, runs=1, rep=0):
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    torch.manual_seed(seed + 23451 * rep)
    rng = np.random.default_rng(seed)
    torch.set_num_threads(1)
    one = np.arange(N)[train]
    o, a, y = draw_obs(k, pi, one, runs, rng)
    if model == "blind":
        yfix = np.array([(y[a == j].sum() + 0.5) / ((a == j).sum() + 1) for j in (0, 1)])
        pfix = np.array([(a[o == j].sum() + 0.5) / ((o == j).sum() + 1) for j in (0, 1)])
        return law(np.full(N, o.mean()), np.tile(yfix, (N, 2, 1))), np.tile(pfix, (N, 1))
    if model == "bin":
        hits = np.bincount((2 * o + a).ravel(), weights=y.ravel(), minlength=4)
        cnt = np.bincount((2 * o + a).ravel(), minlength=4)
        yfix = (hits + 0.5) / (cnt + 1.0)
        pfix = (cnt.reshape(2, 2)[:, 1] + 0.5) / (cnt.reshape(2, 2).sum(1) + 1.0)
        return law(np.full(N, o.mean()), np.tile(yfix.reshape(2, 2), (N, 1, 1))), np.tile(
            pfix, (N, 1)
        )
    assert model == "mlp"
    return fit_mlp(features()[np.repeat(one, runs)], o, a, y, features(), seed, rep, iters)


def fit_mlp(trainx, o, a, y, testx, seed, rep=0, iters=450, save_path=None):
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    torch.manual_seed(seed + 23451 * rep)
    torch.set_num_threads(1)
    feat = torch.tensor(trainx, dtype=torch.float32)
    f = torch.tensor(testx, dtype=torch.float32)
    yarr = torch.tensor(np.c_[o.ravel(), y.ravel(), a.ravel()], dtype=torch.float32)
    cols = torch.tensor(np.c_[np.zeros(o.size, dtype=int), 1 + (o * 2 + a).ravel(), 5 + o.ravel()])
    net = nn.Sequential(nn.Linear(3, 48), nn.SiLU(), nn.Linear(48, 48), nn.SiLU(), nn.Linear(48, 7))
    opt = torch.optim.AdamW(net.parameters(), lr=0.008, weight_decay=0.012)
    for i in range(iters):
        ids = torch.randint(len(feat), (384,))
        loss = F.binary_cross_entropy_with_logits(net(feat[ids]).gather(1, cols[ids]), yarr[ids])
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
    if save_path is not None:
        np.savez(save_path, **{key: val.detach().numpy() for key, val in net.state_dict().items()})
    with torch.no_grad():
        ans = net(f).numpy().astype(float)
    return rows(ans)


def ensemble(k, pi, split, seed, model="mlp", runs=1, seeds=3):
    # Vary the training seed across members while keeping the logged sample fixed.
    variants = [
        fit(k, pi, SPLIT[split], seed, model=model, runs=runs, rep=r)
        for r in range(seeds if model == "mlp" else 1)
    ]
    return tuple(np.mean(z, axis=0) for z in zip(*variants))


def save_defaults():
    policy = supervisor()
    ref = kernel()
    for model in ("blind", "bin", "mlp"):
        q, cl = ensemble(ref, policy, "train", SEED + 10, model)
        np.savez_compressed(OUT / f"model-{model}.npz", q=q, pi=cl)
    for j, beta in enumerate((-2, -1, 0, 1, 2)):
        true = kernel(beta)
        k, pi = ensemble(true, policy, "pilot", SEED + 100 + j)
        np.savez_compressed(OUT / f"pilot-{beta}.npz", k=k, pi=pi)
        print(
            "shift",
            beta,
            "O",
            np.round(true[:, 1, 0, :].sum(-1).mean(), 3),
            "pred. TV",
            np.round(
                np.abs(joint(k, policy) - joint(true, policy)).sum(1)[SPLIT["test"]].mean() / 2, 3
            ),
            flush=True,
        )


if __name__ == "__main__":
    save_defaults()
