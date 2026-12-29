"""Record success at both the original and shifted goals on each FetchPush run."""

from confirm_data import (
    STUDY,
    SCENES,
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
from frontier import A, O, Y
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from time import monotonic
import argparse

CACHE = OUT / "offset"
CACHE.mkdir(parents=True, exist_ok=True)
SEED = 921518367
NR = 16384
NP = 32768
NV = 131072
N = NP + NV
SHARDS = 48
SHIFTS = (0.0, -0.04)


def design():
    rng = np.random.default_rng(SEED)
    xr = rng.uniform(LO, HI, (NR, 3))
    x = rng.uniform(LO, HI, (N, 3))
    speed = rng.integers(0, len(STRENGTHS), (N, 2))
    rnd = rng.random((N, 2))
    return xr, x, speed, rnd


def outcomes(v, scene):
    d = v[3:6].copy()
    d[0] -= scene[2]
    assert abs(np.linalg.norm(d) - v[-1]) < 1e-10
    return np.array(
        [int(v[-1] < TOL), int(np.linalg.norm(d - np.array([SHIFTS[1], 0.0, 0.0])) < TOL)]
    )


def one_run(env, sim, scene, s, u):
    pi = strategies(scene)
    v = launch(env, sim, scene, STRENGTHS[s], lambda o: COMMAND[int(u < pi[o])])
    o = int(v[0] >= CUT)
    a = int(u < pi[o])
    return 4 * o + 2 * a + outcomes(v, scene)


def shard(job):
    k, kind = job
    start = monotonic()
    xr, x, speed, rnd = design()
    env, sim = initialize()
    if kind == "ref":
        ids = np.arange(k, NR, SHARDS)
        val = np.full((len(ids), 9, 2, 3), -1, np.int8)
        for ii, i in enumerate(ids):
            for j, s in enumerate(STRENGTHS):
                for a, cmd in enumerate(COMMAND):
                    v = launch(env, sim, xr[i], s, cmd)
                    val[ii, j, a, 0] = int(v[0] >= CUT)
                    val[ii, j, a, 1:] = outcomes(v, xr[i])
        assert np.array_equal(val[:, :, 0, 0], val[:, :, 1, 0])
    else:
        ids = np.arange(k, N, SHARDS)
        val = np.full((len(ids), 2, 2), -1, np.int8)
        for ii, i in enumerate(ids):
            for h in range(1 + int(i >= NP + NV // 2)):
                val[ii, h] = one_run(env, sim, x[i], speed[i, h], rnd[i, h])
    env.close()
    np.save(CACHE / f"{kind}-{k}.npy", val)
    return kind, k, round(monotonic() - start, 2)


def collate():
    xr, x, speed, rnd = design()
    data = np.full((NR, 9, 2, 3), -1, np.int8)
    obs = np.full((N, 2, 2), -1, np.int8)
    for k in range(SHARDS):
        data[k::SHARDS] = np.load(CACHE / f"ref-{k}.npy")
        obs[k::SHARDS] = np.load(CACHE / f"val-{k}.npy")
    orig = np.load(STUDY / "bank.npz")
    previous = np.load(OUT / "confirmation" / "data.npz")["x"].reshape(-1, 3)
    allx = np.vstack([SCENES, orig["r"], orig["x"].reshape(-1, 3), previous, xr, x])
    assert len(allx) == len(np.unique(allx, axis=0))
    assert (data >= 0).all() and np.array_equal(data[:, :, 0, 0], data[:, :, 1, 0])
    valid = obs[:, :, 0] >= 0
    assert np.array_equal(valid, obs[:, :, 1] >= 0)
    assert (
        valid[:, 0].all() and (~valid[: NP + NV // 2, 1]).all() and valid[NP + NV // 2 :, 1].all()
    )
    assert np.array_equal(obs[:, :, 0] // 2, obs[:, :, 1] // 2)
    law = strategies(x)
    p = law[np.arange(N)[:, None], O[obs[:, :, 0]]]
    assert np.array_equal(A[obs[:, :, 0]][valid], (rnd < p)[valid].astype(int))
    prop = np.where(A[obs[:, 0, 0]], p[:, 0], 1.0 - p[:, 0])
    env, sim = initialize()
    checked = 0
    for idx in np.linspace(0, NR - 1, 16, dtype=int):
        for a, cmd in enumerate(COMMAND):
            j = (idx + 3 * a) % 9
            v = launch(env, sim, xr[idx], STRENGTHS[j], cmd)
            assert np.array_equal(data[idx, j, a], np.r_[int(v[0] >= CUT), outcomes(v, xr[idx])])
            checked += 1
    for i in np.linspace(0, N - 1, 32, dtype=int):
        for h in np.where(valid[i])[0]:
            a = A[obs[i, h, 0]]
            v = launch(env, sim, x[i], STRENGTHS[speed[i, h]], COMMAND[a])
            assert np.array_equal(obs[i, h], 4 * int(v[0] >= CUT) + 2 * a + outcomes(v, x[i]))
            checked += 1
    env.close()
    paths = NR * 18 + int(valid.sum())
    assert paths == 524288
    np.savez_compressed(CACHE / "data.npz", r=xr, x=x, data=data, obs=obs, prop=prop)
    print("unique scenes", NR + len(x), "paths", paths, "verified", checked, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=6)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    jobs = [
        (k, kind)
        for kind in ("ref", "val")
        for k in range(SHARDS)
        if not args.resume or not (CACHE / f"{kind}-{k}.npy").exists()
    ]
    start = monotonic()
    with ProcessPoolExecutor(max_workers=args.jobs) as p:
        for i, r in enumerate(p.map(shard, jobs)):
            print(i + 1, "of", len(jobs), r, round(monotonic() - start, 1), flush=True)
    collate()
