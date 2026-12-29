"""Generate FetchPush logs with comparison bits on a subset of runs."""

from single_data import (
    scoring,
    initialize,
    LO,
    HI,
    CUT,
    STRENGTHS,
    COMMAND,
    launch,
    OUT,
    STUDY,
    SCENES,
)
from pathlib import Path
from time import monotonic
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import argparse

ROOT = OUT / "budget"
ROOT.mkdir(exist_ok=True, parents=True)
SEED = 812729764
NR, NP, NV, K = 16384, 65536, 262144, 4096
S = 96


def knots(k=K):
    edge = k // 16
    return np.r_[np.linspace(0.0, 0.05, edge + 1)[:-1], np.geomspace(0.05, 1.0, k - edge + 1)]


def rule(x, p):
    v = 2 * ((x - LO) / (HI - LO)) - 1.0
    if p == 0:
        return np.array([0.74, 0.26]) + 0.20 * v[..., 2:3]
    assert p == 1
    return np.array([0.68, 0.32]) + 0.075 * v[..., 2:3] + 0.18 * v[..., 0:1] * v[..., 1:2]


def inputs(p):
    gen = np.random.default_rng(np.random.SeedSequence([SEED, p]))
    if p == 2:
        return gen.uniform(LO, HI, (NR, 3))
    x = gen.uniform(LO, HI, (NP + NV, 3))
    return x, gen.integers(0, 9, size=len(x)), gen.random(len(x))


def part(k, p):
    return ROOT / (f"log-{p}-{k}.npz" if p < 2 else f"full-{k}.npy")


def block(job):
    k, p = job
    st = monotonic()
    env, sim = initialize()
    if p < 2:
        x, j, u = inputs(p)
        ix = np.arange(k, len(x), S)
        prob = rule(x[ix], p)
        t = knots()
        z = np.full((len(ix), 6), -1, dtype=np.int8)
        for r, i in enumerate(ix):
            v = launch(
                env, sim, x[i], STRENGTHS[j[i]], lambda o: COMMAND[int(u[i] < prob[r, int(o)])]
            )
            o = int(v[0] >= CUT)
            a = int(u[i] < prob[r, o])
            d = prob[r, o] if a else 1.0 - prob[r, o]
            z[r, :2] = o, a
            z[r, 2:5] = scoring(v, x[i])
            if NP <= i < NP + K:
                z[r, 5] = d > t[i - NP]
        np.savez(part(k, p), records=z)
    else:
        x = inputs(p)
        ix = np.arange(k, len(x), S)
        z = np.empty((len(ix), 9, 2, 4), np.int8)
        for j, i in enumerate(ix):
            for h, u in enumerate(STRENGTHS):
                for a, cmd in enumerate(COMMAND):
                    v = launch(env, sim, x[i], u, cmd)
                    z[j, h, a, 0] = int(v[0] >= CUT)
                    z[j, h, a, 1:] = scoring(v, x[i])
        assert np.array_equal(z[:, :, 0, 0], z[:, :, 1, 0])
        np.save(part(k, p), z)
    env.close()
    return k, p, len(ix), round(monotonic() - st, 1)


def join():
    x0 = inputs(2)
    points = [
        x0,
        SCENES,
        np.load(STUDY / "bank.npz")["r"],
        np.load(STUDY / "bank.npz")["x"].reshape(-1, 3),
        np.load(OUT / "confirmation" / "data.npz")["x"].reshape(-1, 3),
        np.load(OUT / "offset" / "data.npz")["r"],
        np.load(OUT / "offset" / "data.npz")["x"],
        np.load(OUT / "single" / "reference.npz")["x"],
        np.load(OUT / "single" / "ordinary.npz")["x"],
    ]
    env, sim = initialize()
    checks = 0
    for p in range(2):
        x, j, u = inputs(p)
        points.append(x)
        z = np.full((len(x), 6), -1, dtype=np.int8)
        for k in range(S):
            z[k::S] = np.load(part(k, p))["records"]
        assert np.isin(z[:, :5], [0, 1]).all()
        assert (z[:NP, 5] == -1).all() and (z[NP + K :, 5] == -1).all()
        pr = rule(x, p)[np.arange(len(x)), z[:, 0]]
        assert np.array_equal(z[:, 1], u < pr)
        d = np.where(z[:, 1], pr, 1.0 - pr)
        bits = z[NP : NP + K, 5]
        assert np.array_equal(bits, d[NP : NP + K] > knots()[:-1])
        for i in np.linspace(0, len(x) - 1, 48, dtype=int):
            a = z[i, 1]
            v = launch(env, sim, x[i], STRENGTHS[j[i]], COMMAND[a])
            assert np.array_equal(scoring(v, x[i]), z[i, 2:5]) and int(v[0] >= CUT) == z[i, 0]
            checks += 1
        np.savez_compressed(
            ROOT / f"ordinary-{p}.npz", x=x, records=z[:, :5], bit=bits.astype(bool)
        )
    z = np.full((NR, 9, 2, 4), -1, np.int8)
    for k in range(S):
        z[k::S] = np.load(part(k, 2))
    assert np.isin(z, [0, 1]).all() and np.array_equal(z[:, :, 0, 0], z[:, :, 1, 0])
    for i in np.linspace(0, NR - 1, 24, dtype=int):
        for a, cmd in enumerate(COMMAND):
            h = (i + 5 * a) % 9
            v = launch(env, sim, x0[i], STRENGTHS[h], cmd)
            assert np.array_equal(z[i, h, a, 1:], scoring(v, x0[i])) and z[i, h, a, 0] == int(
                v[0] >= CUT
            )
            checks += 1
    env.close()
    np.savez_compressed(ROOT / "reference.npz", x=x0, law=z)
    v = np.vstack(points)
    assert len(v) == len(np.unique(v, axis=0))
    print(
        "unique checked",
        len(v),
        "fresh starts",
        2 * (NP + NV) + NR,
        "rollouts",
        2 * (NP + NV) + 18 * NR,
        "rechecks",
        checks,
        flush=True,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=6)
    cli.add_argument("--resume", action="store_true")
    a = cli.parse_args()
    todo = [(k, p) for k in range(S) for p in (0, 1, 2) if not a.resume or not part(k, p).exists()]
    st = monotonic()
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for ix, item in enumerate(pool.map(block, todo)):
            if ix % 4 == 0:
                print("jobs", ix + 1, "/", len(todo), item, round(monotonic() - st, 1), flush=True)
    join()
