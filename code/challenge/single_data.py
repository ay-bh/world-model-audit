"""Collect one-bit FetchPush logs and separate data for reference calculations."""

from offset_data import (
    SCENES,
    STUDY,
    strategies,
    initialize,
    LO,
    HI,
    TOL,
    CUT,
    STRENGTHS,
    COMMAND,
    launch,
    OUT,
)
from time import monotonic
from concurrent.futures import ProcessPoolExecutor
import argparse
import numpy as np
from pathlib import Path

ROOT = OUT / "single"
ROOT.mkdir(parents=True, exist_ok=True)
SEED = 37081095
NR = 32768
NP = 65536
NV = 262144
SHARDS = 96
SHIFT = np.array([0.0, -0.03, -0.04])


def new_starts():
    g = np.random.default_rng(SEED)
    x = g.uniform(LO, HI, (NP + NV, 3))
    r = g.uniform(LO, HI, (NR, 3))
    speeds = g.integers(0, 9, size=len(x))
    driver = g.random(len(x))
    left = np.r_[0.0, np.geomspace(1 / NV, 1.0, NV)[:-1]]
    return x, r, speeds, driver, left


def scoring(v, x):
    d = v[3:6].copy()
    d[0] -= x[2]
    dst = np.sqrt((d[0] - SHIFT) ** 2 + d[1] ** 2 + d[2] ** 2)
    assert abs(dst[0] - v[-1]) < 1.0e-10
    return (dst < TOL).astype(np.int8)


def compute(work):
    which, k = work
    start = monotonic()
    x, r, speed, rnd, left = new_starts()
    env, sim = initialize()
    if which == "run":
        ids = np.arange(k, len(x), SHARDS)
        records = np.empty((len(ids), 6), dtype=np.int8)
        other = np.empty((len(ids), 2))
        for j, i in enumerate(ids):
            pi = strategies(x[i])
            v = launch(env, sim, x[i], STRENGTHS[speed[i]], lambda o: COMMAND[int(rnd[i] < pi[o])])
            o = int(v[0] >= CUT)
            a = int(rnd[i] < pi[o])
            issued = pi[o] if a else 1.0 - pi[o]
            msg = int(issued > left[i - NP]) if i >= NP else -1
            records[j, :2] = o, a
            records[j, 2:5] = scoring(v, x[i])
            records[j, 5] = msg
            other[j, :] = pi[o], issued
        np.savez(ROOT / f"run-{k}.npz", record=records, policy=other)
    else:
        ids = np.arange(k, len(r), SHARDS)
        z = np.empty((len(ids), 9, 2, 4), np.int8)
        for j, i in enumerate(ids):
            for h, u in enumerate(STRENGTHS):
                for a, cmd in enumerate(COMMAND):
                    v = launch(env, sim, r[i], u, cmd)
                    z[j, h, a, 0] = int(v[0] >= CUT)
                    z[j, h, a, 1:] = scoring(v, r[i])
        assert np.array_equal(z[:, :, 0, 0], z[:, :, 1, 0])
        np.save(ROOT / f"reference-{k}.npy", z)
    env.close()
    return which, k, round(monotonic() - start, 1)


def join():
    x, r, speed, rnd, left = new_starts()
    records = np.full((NP + NV, 6), -1, np.int8)
    policy = np.full((NP + NV, 2), np.nan)
    z = np.full((NR, 9, 2, 4), -1, np.int8)
    for k in range(SHARDS):
        item = np.load(ROOT / f"run-{k}.npz")
        records[k::SHARDS] = item["record"]
        policy[k::SHARDS] = item["policy"]
        z[k::SHARDS] = np.load(ROOT / f"reference-{k}.npy")
    assert np.isin(records[:, :5], [0, 1]).all() and (records[:NP, 5] == -1).all()
    assert np.isin(z, [0, 1]).all() and np.array_equal(z[:, :, 0, 0], z[:, :, 1, 0])
    assert np.array_equal(records[NP:, 5], policy[NP:, 1] > left)
    assert np.array_equal(records[:, 1], rnd < policy[:, 0])
    assert np.max(abs(policy[:, 0] - strategies(x)[np.arange(len(x)), records[:, 0]])) < 1e-12
    old = np.load(STUDY / "bank.npz")
    existing = np.load(OUT / "offset" / "data.npz")
    earlier = np.load(OUT / "confirmation" / "data.npz")
    points = np.vstack(
        [
            x,
            r,
            SCENES,
            earlier["x"].reshape(-1, 3),
            old["r"],
            old["x"].reshape(-1, 3),
            existing["r"],
            existing["x"],
        ]
    )
    assert len(points) == len(np.unique(points, axis=0))
    env, sim = initialize()
    checks = 0
    for i in np.linspace(0, len(x) - 1, 48, dtype=int):
        a = records[i, 1]
        v = launch(env, sim, x[i], STRENGTHS[speed[i]], COMMAND[a])
        assert (
            np.array_equal(scoring(v, x[i]), records[i, 2:5]) and int(v[0] >= CUT) == records[i, 0]
        )
        checks += 1
    for i in np.linspace(0, len(r) - 1, 24, dtype=int):
        for a, cmd in enumerate(COMMAND):
            u = (i + 5 * a) % 9
            v = launch(env, sim, r[i], STRENGTHS[u], cmd)
            assert np.array_equal(z[i, u, a, 1:], scoring(v, r[i])) and z[i, u, a, 0] == int(
                v[0] >= CUT
            )
            checks += 1
    env.close()
    np.savez_compressed(ROOT / "reference.npz", x=r, law=z)
    np.savez_compressed(ROOT / "comparators.npz", prob1=policy[NP:, 0], issued=policy[NP:, 1])
    np.savez_compressed(
        ROOT / "ordinary.npz", x=x, records=records[:, :5], bit=records[NP:, 5].astype(bool)
    )
    print(
        "fresh starts",
        len(x) + len(r),
        "rollouts",
        len(x) + 18 * len(r),
        "checks",
        checks,
        flush=True,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=6)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    jobs = [
        (name, i)
        for name in ("run", "reference")
        for i in range(SHARDS)
        if not args.resume
        or not (ROOT / (f"run-{i}.npz" if name == "run" else f"reference-{i}.npy")).exists()
    ]
    start = monotonic()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for j, ans in enumerate(pool.map(compute, jobs)):
            print(
                "completed", j + 1, "/", len(jobs), ans, round(monotonic() - start, 1), flush=True
            )
    join()
