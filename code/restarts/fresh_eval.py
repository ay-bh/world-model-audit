"""Compare FetchPush audits across independent pilot samples."""

from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import pandas as pd
import numpy as np
from fresh_scene import features, strategies, PILOTS, NPIL, NVAL, NREF, STUDY, SEED
from scores import score, exactmean, lcb, residual
from frontier import solve, joint, O, A, Y, bit
from fit_push import fit_mlp, supervisor, kernel, draw_obs, SPLIT, SCENES, OUT, SEED as ORIG
from time import monotonic
import argparse

NREP = 512
METHODS = ["R", "C", "pair", "probability", "match", "policy", "clone"]
BUDGETS = [0.01, 0.02, 0.05]


def fit_ensemble(train_x, oo, aa, yy, test_x, seed, prefix=None):
    runs = [
        fit_mlp(
            features(train_x),
            oo,
            aa,
            yy,
            features(test_x),
            seed,
            rep,
            save_path=STUDY / f"{prefix}-{rep}.npz" if prefix else None,
        )
        for rep in range(3)
    ]
    return tuple(np.mean(z, axis=0) for z in zip(*runs))


def train_candidate():
    r, x, *_ = __import__("fresh_scene").inputs()
    test_x = np.concatenate([SCENES, r, x[:, NPIL:].reshape(-1, 3)])
    ix = np.arange(NPIL)
    seed = ORIG + 10
    o, a, y = draw_obs(kernel(), supervisor(), ix, 1, np.random.default_rng(seed))
    q, _ = fit_ensemble(SCENES[:NPIL], o, a, y, test_x, seed, "candidate")
    check = np.max(abs(q[: len(SCENES)] - np.load(OUT / "model-mlp.npz")["q"]))
    print("frozen model max difference", check, flush=True)
    assert check < 2.0e-6
    np.savez_compressed(STUDY / "fixed.npz", q=q[len(SCENES) :])


def estimates(k, pi, q, r, gamma, record_calibration=False):
    zhat = joint(r, gamma)
    rr, cc, f, g, _ = map(np.asarray, zip(*(solve(v, h) for v, h in zip(zhat, q))))
    G, val, _, floor = score(r, q)
    vp = residual(q, pi, val)
    vg = residual(q, gamma, val)

    pr = bit(pi)[:, O, A]
    pg = bit(gamma)[:, O, A]
    loss = (1.0 - pg / pr).clip(0, 1.0)
    clone = val - vg[:, None]
    hidden = (gamma**2 + (1.0 - gamma) ** 2)[:, O] - 2 * pg
    assert hidden.min() >= -1.000001 and hidden.max() <= 1.000001
    table = np.stack([f, g, clone - loss, val - vp[:, None], clone, hidden, pr], axis=-1)
    if k is None:
        return table, G, floor
    z = joint(k, pi)
    v = np.abs(z - joint(q, pi)).sum(-1) / 2
    means = (z[:, :, None] * table).sum(axis=1)
    pair = exactmean(G, z)
    assert np.max(pair - means[:, 3]) < 1.0e-8
    assert np.max(means[:, :4] - v[:, None]) < 1.0e-6
    expected = dict(zip(["R", "C", "probability", "policy", "clone"], means.mean(0)[:5]))
    expected["V"] = v.mean()
    expected["pair"] = pair.mean()
    expected["match"] = means[:, 4].mean() - np.sqrt(
        0.5 * (means[:, 5] + means[:, 6]).mean().clip(min=0)
    )
    return table, G, floor, z, expected


def evaluate(t, G, floor, idx, obs1, obs2, agree):
    n = obs1.shape[-1]
    h = n // 2
    s = t[idx, obs1]
    paired = G[idx[:, :h], obs1[:, :h], obs2]
    lower = np.column_stack([lcb(s[:, :, j], -2.0 if j == 2 else -1.0) for j in range(5)])
    upper = (s[:, :, 5] + agree).mean(1) + 3.0 * np.sqrt(np.log(1 / 0.025) / (2 * n))
    corr = np.sqrt(0.5 * upper.clip(min=0))
    evidence = (lcb(s[:, :, 4], -1.0, alpha=0.025) - corr).clip(min=0)
    return np.column_stack(
        [
            lower[:, 0],
            lower[:, 1],
            lcb(paired, floor),
            lower[:, 2],
            evidence,
            lower[:, 3],
            lower[:, 4],
        ]
    )


def draw(cdf, ix, rng):
    return np.minimum(7, (cdf[ix] < rng.random(ix.shape + (1,))).sum(-1))


def bank_bounds(t, G, floor, z, rng):
    cdf = z.cumsum(axis=1)
    result = []
    for j in range(0, NREP, 32):
        ix = rng.integers(0, NREF, size=(min(NREP - j, 32), NVAL))
        l = draw(cdf, ix, rng)
        r = draw(cdf, ix[:, : NVAL // 2], rng)
        agree = rng.random(l.shape) < t[ix, l, 6]
        result.append(evaluate(t, G, floor, ix, l, r, agree))
    return np.concatenate(result, axis=0)


def run(j):
    start = monotonic()
    bank = np.load(STUDY / "bank.npz")
    real = bank["k"]
    ob = bank["obs"][j]
    x = bank["x"][j]
    xt = np.vstack([bank["r"], x[NPIL:]])
    pi = strategies(xt)
    q0 = np.load(STUDY / "fixed.npz")["q"]
    q = np.concatenate([q0[:NREF], q0[NREF + j * NVAL : NREF + (j + 1) * NVAL]])
    u = ob[:NPIL, 0]
    k, ph = fit_ensemble(x[:NPIL], O[u], A[u], Y[u], xt, SEED + 700 + j)
    s = slice(None, NREF)
    t, G, floor, z, expected = estimates(real, pi[s], q[s], k[s], ph[s])
    bounds = bank_bounds(t, G, floor, z, np.random.default_rng([SEED, 321, j]))
    s = slice(NREF, None)
    tt, Gd, fd = estimates(None, pi[s], q[s], k[s], ph[s])
    assert fd == floor
    direct = evaluate(
        tt,
        Gd,
        fd,
        np.arange(NVAL)[None, :],
        ob[None, NPIL:, 0],
        ob[None, NPIL : NPIL + NVAL // 2, 1],
        bank["agree"][None, j],
    )[0]
    np.savez_compressed(
        STUDY / f"check-{j}.npz",
        bounds=bounds,
        direct=direct,
        k=k,
        ph=ph,
        mu=np.array([expected[a] for a in METHODS]),
        v=expected["V"],
    )
    return j, round(monotonic() - start, 1), np.round(direct, 4)


def summarize():
    rows = []
    for j in range(PILOTS):
        x = np.load(STUDY / f"check-{j}.npz")
        for i, name in enumerate(METHODS):
            b = x["bounds"][:, i]
            rows.append(
                dict(
                    pilot=j,
                    method=name,
                    bankV=float(x["v"]),
                    mean_score=float(x["mu"][i]),
                    median_bank=np.median(b),
                    bankmean=b.mean(),
                    direct=x["direct"][i],
                    exceedsV=sum(b > x["v"] + 1.0e-9) / len(b),
                    **{f"greater{int(100 * d)}": np.mean(b > d) for d in BUDGETS},
                )
            )
    df = pd.DataFrame(rows)
    df.to_csv(STUDY / "summary.csv", index=False)
    print(df.groupby("method").mean().drop(columns=["pilot"]).round(5).to_string())
    print("DIRECT medians", df.groupby("method").direct.median())
    print("Bank means, SD of rejection difference across pilots")
    x = df.pivot(index="pilot", columns="method", values="greater5")
    u = x.pair - x.C
    print("n", len(x), "mean", u.mean(), "sd", u.std(ddof=1))
    print("independent pilots", len(x), "resamples per pilot", NREP)


def ref():
    bank = np.load(STUDY / "bank.npz")
    q = np.load(STUDY / "fixed.npz")["q"][:NREF]
    p = bank["k"]
    pi = strategies(bank["r"])
    z = joint(p, pi)
    v = np.abs(z - joint(q, pi)).sum(1) / 2
    rc = np.array([solve(a, c, False) for a, c in zip(z, q)])
    assert np.max(rc[:, 1] - v) < 1.0e-7
    df = pd.DataFrame(dict(r=rc[:, 0], c=rc[:, 1], v=v, gap=v - rc[:, 1]))
    print(df.mean().round(6).to_string(), df.sem().round(6).to_string())
    df.to_csv(STUDY / "reference.csv", index=False)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=5)
    cli.add_argument("--fit-only", action="store_true")
    cli.add_argument("--results-only", action="store_true")
    args = cli.parse_args()
    if not args.results_only:
        train_candidate()
        if args.fit_only:
            raise SystemExit
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for x in pool.map(run, range(PILOTS)):
                print(*x, flush=True)
        ref()
    summarize()
