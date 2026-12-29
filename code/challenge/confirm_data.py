"""Simulate fresh FetchPush runs for the equal-budget comparison."""

from pathlib import Path
import sys, numpy as np, argparse
from concurrent.futures import ProcessPoolExecutor
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "restarts"))
from fresh_scene import (
    STUDY,
    strategies,
    rollout,
    SCENES,
    initialize,
    LO,
    HI,
    TOL,
    CUT,
    STRENGTHS,
    COMMAND,
    launch,
)
from frontier import A, O

OUT = STUDY.parents[1] / "challenge"
CACHE = OUT / "confirmation"
CACHE.mkdir(exist_ok=True, parents=True)
SEED = 473820461
GROUPS = 24
N = 16384
PILOTS = (2048, 8192)
SECOND = N - (N - PILOTS[0]) // 2
SHARDS = 4


def inputs(j):
    rng = np.random.default_rng([SEED, j])
    x = rng.uniform(LO, HI, (N, 3))
    speed = rng.integers(0, len(STRENGTHS), (N, 2))
    U = rng.random((N, 2))
    aux = rng.random(N)
    return x, speed, U, aux


def block(item):
    start = monotonic()
    j, k = item
    ids = np.arange(k, N, SHARDS)
    x, speed, U, aux = inputs(j)
    e, sim = initialize()
    v = np.full((len(ids), 2), -1, dtype=np.int8)
    for ix, r in enumerate(ids):
        for a in range(1 + int(r >= SECOND)):
            v[ix, a] = rollout(e, sim, x[r], speed[r, a], U[r, a])
    e.close()
    np.save(CACHE / f"piece-{j}-{k}.npy", v)
    return j, k, round(monotonic() - start, 1)


def group(j):
    x, speed, U, aux = inputs(j)
    v = np.full((N, 2), -1, dtype=np.int8)
    for k in range(SHARDS):
        v[k::SHARDS] = np.load(CACHE / f"piece-{j}-{k}.npy")
    assert (v[:, 0] >= 0).all() and (v[SECOND:, 1] >= 0).all() and (v[:SECOND, 1] == -1).all()
    pi = strategies(x)
    a = A[v[:, 0]]
    p = pi[np.arange(N), O[v[:, 0]]]
    p2 = pi[np.arange(SECOND, N), O[v[SECOND:, 1]]]
    assert np.array_equal(U[:, 0] < p, a) and np.array_equal(U[SECOND:, 1] < p2, A[v[SECOND:, 1]])
    prop = np.where(a, p, 1 - p)
    match = (aux < p) == a
    return x, v, prop, match


def collate():
    x, obs, prop, match = map(np.stack, zip(*(group(j) for j in range(GROUPS))))
    a = np.load(STUDY / "bank.npz")
    z = np.vstack([SCENES, a["r"], a["x"].reshape(-1, 3), x.reshape(-1, 3)])
    assert len(np.unique(z, axis=0)) == len(z)
    e, sim = initialize()
    checked = 0
    for j in range(GROUPS):
        _, speed, U, _ = inputs(j)
        for i in (17, 2057, 8201, SECOND + 5, N - 12):
            for v in range(1 + int(i >= SECOND)):
                a = obs[j, i, v]
                y = launch(e, sim, x[j, i], STRENGTHS[speed[i, v]], COMMAND[A[a]])
                assert int(y[0] >= CUT) * 4 + 2 * A[a] + int(y[-1] < TOL) == a
                checked += 1
    e.close()
    np.savez_compressed(CACHE / "data.npz", x=x, obs=obs, prop=prop, match=match)
    print("unique scenes", len(x) * N, "paths", (obs >= 0).sum(), "rechecked", checked, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--reuse-blocks", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    todo = [
        (j, k)
        for j in range(GROUPS)
        for k in range(SHARDS)
        if not args.reuse_blocks or not (CACHE / f"piece-{j}-{k}.npy").exists()
    ]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for i, res in enumerate(pool.map(block, todo)):
            print(
                "block",
                i + 1,
                "of",
                len(todo),
                res,
                "elapsed",
                round(monotonic() - start, 1),
                flush=True,
            )
    collate()
    print("seconds", round(monotonic() - start, 1), flush=True)
