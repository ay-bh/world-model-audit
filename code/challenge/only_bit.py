"""Audit FetchPush using ordinary records and one extra bit per validation run."""

from pathlib import Path
import sys, csv
import numpy as np
import torch
from torch import nn
from torch.nn.functional import binary_cross_entropy_with_logits as loss

TRAIN = 65536
N = 262144
FIT_SEED = 37081385
RISK = 0.025
STAKES = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])
BASE = Path(__file__).resolve().parent
torch.set_num_threads(1)


def network():
    return nn.Sequential(
        nn.Linear(3, 48), nn.SiLU(), nn.Linear(48, 48), nn.SiLU(), nn.Linear(48, 7)
    )


def inputs(x):
    lower = np.array([0.101, -0.012, 0.095])
    upper = np.array([0.119, 0.012, 0.135])
    return torch.tensor(2.0 * ((x - lower) / (upper - lower)) - 1.0, dtype=torch.float32)


def dist(p):
    return np.stack([1 - p, p], axis=-1)


def predict(net, x):
    with torch.inference_mode():
        l = net(x).numpy().astype(float)
    t = 1.0 / (1.0 + np.exp(-np.clip(l, -50.0, 50.0)))
    return dist(t[:, 0])[:, :, None, None] * dist(t[:, 1:5].reshape(-1, 2, 2)), t[:, 5:7]


def model(x):
    out = []
    for k in range(3):
        w = np.load(BASE / f"candidate-{k}.npz", allow_pickle=False)
        net = network()
        net.load_state_dict({a: torch.from_numpy(v) for a, v in w.items()})
        net.eval()
        out.append(predict(net, x)[0])
    return np.mean(out, axis=0)


def pilot(x, u, o, a, y):
    target = torch.tensor(np.column_stack([o, y, a]), dtype=torch.float32)
    index = torch.tensor(
        np.column_stack([np.zeros(len(o), dtype=int), 1 + 2 * o + a, 5 + o]), dtype=torch.long
    )
    runs = []
    for k in range(3):
        torch.manual_seed(FIT_SEED + k * 23451)
        net = network()
        opt = torch.optim.AdamW(net.parameters(), lr=0.008, weight_decay=0.012)
        for _ in range(450):
            j = torch.randint(len(x), (384,))
            L = loss(net(x[j]).gather(1, index[j]), target[j])
            opt.zero_grad(set_to_none=True)
            L.backward()
            opt.step()
        runs.append(predict(net, u))
    return tuple(np.mean(z, axis=0) for z in zip(*runs))


def lower(s, radius, alpha):
    assert radius >= 1 and s.min() >= -radius - 1.0e-9
    u = np.array([np.log1p(t * s / radius).sum() for t in STAKES])
    return max(
        0.0, (np.expm1((u + np.log(alpha / len(STAKES))) / len(s)) * radius / STAKES).max() - 1.0e-7
    )


def audit(p, q, g, o, a, y, bit):
    n = len(o)
    assert n == N and bit.shape == (n,) and bit.dtype == np.bool_
    e = p > q
    i = np.arange(n)
    proxy = np.where(a == 1, g[i, o], 1.0 - g[i, o])
    price = (q * dist(g)[:, :, :, None] * e).sum(axis=(1, 2, 3))
    hit = e[i, o, a, y]
    # Keep the log order. Each row index fixes the threshold used for its bit.
    t = np.r_[0.0, np.geomspace(1.0 / n, 1.0, n)]
    r = 1.0 - np.minimum(1.0, proxy / t[1:])
    l = np.r_[0.0, 1.0 - np.minimum(1.0, proxy[1:] / t[1:-1])]
    charge = n * bit * (r - l)
    s = (hit & (proxy >= 1.0 / n)) * (1.0 - charge) - price
    B = max(1.0, n * (1.0 - np.exp(-np.log(n) / (n - 1))) + 1.0e-9)
    assert np.min(charge) >= -1.0e-10 and s.max() <= 1.0 + 1.0e-12
    return s, B


def main():
    names = ["ordinary.npz"] + [f"candidate-{k}.npz" for k in range(3)]
    assert all((BASE / x).exists() for x in names)
    data = np.load(BASE / "ordinary.npz", allow_pickle=False)
    assert set(data.files) == {"x", "records", "bit"}
    records = data["records"].astype(np.int64)
    assert records.shape == (TRAIN + N, 5) and np.isin(records, [0, 1]).all()
    xall = inputs(data["x"])
    x, u = xall[:TRAIN], xall[TRAIN:]
    q = model(u)
    ans = []
    for d, cm in enumerate([0, -3, -4]):
        o, a, y = records[:, [0, 1, 2 + d]].T
        p, g = pilot(x, u, o[:TRAIN], a[:TRAIN], y[:TRAIN])
        s, b = audit(p, q, g, o[TRAIN:], a[TRAIN:], y[TRAIN:], data["bit"])
        row = dict(
            shift_cm=cm,
            n=N,
            pilot=TRAIN,
            mean=s.mean(),
            se=s.std(ddof=1) / np.sqrt(N),
            floor=-b,
            risk=RISK,
            lower=lower(s, b, RISK),
            simultaneous=lower(s, b, 0.05 / 48),
        )
        ans.append(row)
        print(row, flush=True)
        if "--cache" in sys.argv:
            np.savez(BASE / f"single-fit-{d}.npz", p=p, gamma=g, s=s)
    if "--cache" in sys.argv:
        np.save(BASE / "single-model.npy", q)
    with (BASE / "bit-only.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(ans[0]))
        w.writeheader()
        w.writerows(ans)


if __name__ == "__main__":
    main()
