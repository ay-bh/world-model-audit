"""Recheck the FetchPush budget results for the selected sensor shift."""

from crosscheck import transition, cs, evalue, PATH, D
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import pandas as pd
import argparse

SRC = D / "budget"


def solve(job):
    j, s = job
    sl = slice(j * 1024, (j + 1) * 1024)
    ref = np.load(SRC / "reference.npz")
    x = ref["x"][sl]
    z = ref["law"][sl]
    q = transition(x).reshape(-1, 8)
    v = (x - [0.110, 0.0, 0.115]) / [0.009, 0.012, 0.020]
    if s == 0:
        theta = 0.74 - 0.48 * np.arange(2) + 0.20 * v[:, 2:3]
    else:
        theta = 0.68 - 0.36 * np.arange(2) + (0.075 * v[:, 2] + 0.18 * v[:, 0] * v[:, 1])[:, None]
    real = np.empty_like(q)
    for i, (o, a, y) in enumerate(PATH):
        keep = (z[:, :, a, 0] == o) & (z[:, :, a, 3] == y)
        real[:, i] = keep.mean(1) * (theta[:, o] if a else 1 - theta[:, o])
    assert np.max(abs(real.sum(1) - 1)) < 1.0e-12
    alt = np.array([cs(u, v) for u, v in zip(q, real)])
    prev = np.load(SRC / f"computed-{s}-{j}.npz")["2"][:, 2]
    return j, s, alt, np.max(abs(prev - alt))


def recompute(s, kind):
    bank = np.load(SRC / f"ordinary-{s}.npz")
    x = bank["x"]
    r = bank["records"].astype(int)
    loc = SRC / f"isolated-{s}"
    save = np.load(loc / "budget-model.npz")
    fit = np.load(loc / "budget-fit-2.npz")
    n0 = 65536
    k = 4096
    n = len(x) - n0
    q = transition(x[n0:])
    e = fit["p"] > save["q"]
    err = abs(q - save["q"]).max()
    assert err < 2.0e-6
    o, a = r[:, 0], r[:, 1]
    y = r[n0:, 4]
    xx = (x - [0.110, 0.0, 0.115]) / [0.009, 0.012, 0.020]
    extra = xx[:, 0] * xx[:, 1] if kind == "interaction" else np.zeros(len(x))
    mat = np.column_stack((np.ones(len(x)), xx, extra, o))
    coef = np.linalg.pinv(mat[:n0]) @ a[:n0]
    g = (mat[n0:, :-1] @ coef[:-1])[:, None] + np.arange(2) * coef[-1]
    g = g.clip(0.05, 0.95)
    assert abs(g - save[kind].clip(0.05, 0.95)).max() < 1.0e-9
    action = a[n0:]
    report = o[n0:]
    hit = e[np.arange(n), report, action, y].astype(float)
    target = np.zeros(n)
    for h, b, z in PATH:
        target += e[:, h, b, z] * q[:, h, b, z] * (g[:, h] if b else 1.0 - g[:, h])
    proxy = g[np.arange(n), report]
    G = np.where(action == 1, proxy, 1.0 - proxy)
    grid = np.r_[np.linspace(0.0, 0.05, 257)[:-1], np.exp(np.linspace(np.log(0.05), 0.0, 3841))]
    grid[256] = 0.05
    size = grid[np.searchsorted(grid, G)]
    base = hit * G / size - target
    debit = np.zeros(k)
    for j in range(1, k):
        t = grid[j]
        if t >= G[j] and bank["bit"][j] and hit[j]:
            debit[j] = k * (G[j] / t - G[j] / grid[j + 1])
    B = k * (1.0 - np.exp(np.log(0.05) / 3840.0)) + 1.0e-9
    assert np.min(debit) >= 0 and np.max(debit) < B
    out = []
    for a in [0.025, 0.05 / 96]:
        lower = evalue(base, a / 2, 1.0)
        stakes = np.array([0.10, 0.25, 0.50, 0.75, 0.95, 0.9999]) / B
        sums = np.log1p(-stakes[:, None] * debit).sum(1)
        lo, hi = 0.0, B
        for _ in range(55):
            v = (lo + hi) / 2
            if np.max(sums - k * np.log1p(-stakes * v)) >= np.log(12.0 / a):
                hi = v
            else:
                lo = v
        out.append(max(0.0, lower - hi))
    return err, out


def run(jobs):
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        runs = list(pool.map(solve, [(j, s) for s in (0, 1) for j in range(16)]))
    orig = pd.read_csv(D / "budget-scores.csv")
    rr = []
    for s, targets in ((0, ["linear"]), (1, ["linear", "interaction"])):
        val = np.concatenate([t[2] for t in runs if t[1] == s])
        diff = max(t[3] for t in runs if t[1] == s)
        assert len(val) == 16384 and diff < 3.0e-6
        for target in targets:
            err, pair = recompute(s, target)
            for a, low in zip((0.025, 0.05 / 96), pair):
                v = np.log(2.0 / a)
                up = (
                    val.mean()
                    + np.sqrt(2.0 * np.var(val, ddof=1) * v / len(val))
                    + 7 * v / (3 * (len(val) - 1))
                    + 1.0e-7
                )
                other = orig.loc[
                    (orig.policy == s)
                    & (orig.shift_cm == -4)
                    & (orig.rule == target)
                    & (orig.k == 4096)
                    & np.isclose(orig.risk, a)
                ].iloc[0]
                ref = other.upper if a > 0.01 else other.joint
                assert abs(ref - up) < 1.0e-6 and abs(other.lower - low) < 1.0e-6
                assert (low > up) == (other.difference > 0)
                rr.append(
                    dict(
                        policy=s,
                        rule=target,
                        risk=a,
                        reference=val.mean(),
                        limit=up,
                        lower=low,
                        difference=low - up,
                        maxC=diff,
                        maxQ=err,
                        changeC=up - ref,
                        changeL=low - other.lower,
                    )
                )
    df = pd.DataFrame(rr)
    df.to_csv(D / "sparse-verify.csv", index=False)
    print(df.to_string(index=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    run(parser.parse_args().jobs)
