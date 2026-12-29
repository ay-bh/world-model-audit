"""Explore changes to the FetchPush task while keeping the fitted model fixed."""

import numpy as np, pandas as pd
from pathlib import Path
import sys, argparse, time
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "restarts"))
from fetch_physics import OUT as RAW, TOL, CUT
from fresh_scene import strategies
from predict import transition
from frontier import solve, joint, bit

OUT = RAW.parent / "challenge"
TEST = slice(4096, 4480)
SCEN = (
    [("nominal", 0)]
    + [("tolerance", a) for a in (2, 3, 4, 6, 7, 8)]
    + [("offset", a) for a in (-4, -2, 2, 4)]
    + [("command", a) for a in (25, 50, 75, 100)]
    + [("progress", a) for a in (3, 4, 6, 7)]
    + [("flip", a) for a in (10, 25, 50, 75, 100)]
)


def world(bank, ix, kind, amount):
    d = bank["dist"][ix]
    x = bank["X"][ix]
    if kind == "offset":
        z = bank["final"][ix].copy()
        z[:, :, :, 0] -= x[:, 2, None, None] + amount / 100.0
        d = np.linalg.norm(z, axis=-1)
    o = (bank["mid"][ix, :, 0] >= (amount / 100.0 if kind == "progress" else CUT)).astype(float)
    y = (d < (amount / 100.0 if kind == "tolerance" else TOL)).astype(float)
    if kind == "command":
        y = (1 - amount / 100.0) * y + (amount / 100.0) * y[:, :, ::-1]
    if kind == "flip":
        o = (1 - amount / 100.0) * o + (amount / 100.0) * (1 - o)
    ans = np.einsum("nso,nsay->noay", bit(o), bit(y)) / 9.0
    assert np.max(abs(ans.sum((1, 3)) - 1)) < 1e-8
    return ans


def experiment(pair):
    k, a = pair
    data = np.load(RAW / "fetch-8192.npz")
    x = data["X"][TEST]
    q = transition(x)
    p = world(data, TEST, k, a)
    ans = []
    for policy, pi in [("goal", strategies(x)), ("fair", np.full((len(q), 2), 0.5))]:
        z = joint(p, pi)
        v = np.abs(z - joint(q, pi)).sum(-1) / 2
        r, c = np.array([solve(one, m, False) for one, m in zip(z, q)]).T
        assert np.max(c - v) < 1e-7 and np.max(r - c) < 1e-7
        ans.append(
            dict(
                scenario=k,
                amount=a,
                policy=policy,
                scenes=len(q),
                R=r.mean(),
                C=c.mean(),
                V=v.mean(),
                gap=(v - c).mean(),
                se=(v - c).std(ddof=1) / np.sqrt(len(c)),
                RG=(v - r).mean(),
            )
        )
    return ans


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=2)
    args = cli.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as p:
        df = pd.DataFrame([item for group in p.map(experiment, SCEN) for item in group])
    df.to_csv(OUT / "scenarios.csv", index=False)
    for a, b in df.groupby("policy"):
        print(a, b.nlargest(5, "gap").round(5).to_string(index=False))
