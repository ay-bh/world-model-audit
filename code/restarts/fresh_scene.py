"""Generate fresh FetchPush scenes with single runs and independent repeats."""

import numpy as np
import argparse
from time import monotonic
from concurrent.futures import ProcessPoolExecutor
from fetch_physics import OUT, LO, HI, TOL, CUT, STRENGTHS, COMMAND, SCENES, initialize, launch
from frontier import bit
from pathlib import Path

STUDY = OUT / "fresh"
STUDY.mkdir(exist_ok=True)
SEED = 415646013
PILOTS = 20
NPIL = 2048
NREF = 4096
NVAL = 4096
NBLOCK = 32


def features(x):
    return (x - LO) / (HI - LO) * 2.0 - 1.0


def strategies(x):
    return np.array([0.74, 0.26]) + features(x)[..., 2:3] * 0.20


def inputs():
    g = np.random.default_rng(SEED)
    ref = g.uniform(LO, HI, (NREF, 3))
    x = g.uniform(LO, HI, (PILOTS, NPIL + NVAL, 3))
    speeds = g.integers(0, len(STRENGTHS), (PILOTS, NPIL + NVAL, 2))
    act = g.random((PILOTS, NPIL + NVAL, 2))
    replay = g.random((PILOTS, NVAL))
    return ref, x, speeds, act, replay


def rollout(env, sim, x, speed, rnd):
    strategy = strategies(x)

    def decision(o):
        return COMMAND[int(rnd < strategy[o])]

    v = launch(env, sim, x, STRENGTHS[speed], decision)
    o = int(v[0] >= CUT)
    a = int(rnd < strategy[o])
    return 4 * o + 2 * a + int(v[-1] < TOL)


def run_shard(j):
    env, sim = initialize()
    ref, x, speed, rnd, aux = inputs()
    start = monotonic()
    if j < NBLOCK:
        loc = np.arange(j, NREF, NBLOCK)
        data = np.empty((len(loc), 9, 2, 2), int)
        for n, i in enumerate(loc):
            for s, u in enumerate(STRENGTHS):
                for a, c in enumerate(COMMAND):
                    v = launch(env, sim, ref[i], u, c)
                    data[n, s, a] = int(v[0] >= CUT), int(v[-1] < TOL)
        assert np.array_equal(data[:, :, 0, 0], data[:, :, 1, 0])
        np.savez(STUDY / f"ref-block-{j}.npz", indices=loc, data=data)
    else:
        k = j - NBLOCK
        out = np.full((NPIL + NVAL, 2), -1, int)
        for n, state in enumerate(x[k]):
            copies = 2 if NPIL <= n < NPIL + NVAL // 2 else 1
            for i in range(copies):
                out[n, i] = rollout(env, sim, state, speed[k, n, i], rnd[k, n, i])
        np.save(STUDY / f"group-{k}.npy", out)
    env.close()
    return j, round(monotonic() - start, 3)


def complete():
    ref, x, speed, rnd, aux = inputs()
    allx = np.vstack([ref, x.reshape(-1, 3), SCENES])
    assert len(np.unique(allx, axis=0)) == len(allx)
    data = np.full((NREF, 9, 2, 2), -1, int)
    for j in range(NBLOCK):
        z = np.load(STUDY / f"ref-block-{j}.npz")
        data[z["indices"]] = z["data"]
    assert (data >= 0).all()
    r = np.eye(2)[data[:, :, 0, 0]]
    y = np.eye(2)[data[:, :, :, 1]]
    kernel = np.einsum("nso,nsay->noay", r, y) / 9
    assert np.allclose(kernel.sum((1, 3)), 1.0)
    out = np.stack([np.load(STUDY / f"group-{k}.npy") for k in range(PILOTS)])
    rep = out >= 0
    assert (
        rep[:, :, 0].all()
        and rep[:, NPIL : NPIL + NVAL // 2, 1].all()
        and rep[:, :, 1].sum() == PILOTS * NVAL // 2
    )
    pi = strategies(x)
    act = out // 2 % 2
    chosen = rnd < np.take_along_axis(pi, (out // 4).clip(0, 1), axis=-1)
    assert (chosen[rep] == act[rep]).all()

    # The second draw at this history is used only for the agreement bit.
    new_action = aux < np.take_along_axis(pi[:, NPIL:], out[:, NPIL:, :1] // 4, axis=-1).squeeze(-1)
    agree = new_action == act[:, NPIL:, 0]
    env, sim = initialize()
    count = 0
    for j in range(0, PILOTS, 2):
        for n in (10, NPIL + 11, NPIL + NVAL - 7):
            a = act[j, n, 0]
            v = launch(env, sim, x[j, n], STRENGTHS[speed[j, n, 0]], COMMAND[a])
            assert 4 * int(v[0] >= CUT) + 2 * a + int(v[-1] < TOL) == out[j, n, 0]
            count += 1
    env.close()
    np.savez_compressed(STUDY / "bank.npz", k=kernel, obs=out, agree=agree, r=ref, x=x)
    print(
        "fresh physics",
        NREF * 18,
        "enumerated",
        int(rep.sum()),
        "actual",
        count,
        "rechecked",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--collate", action="store_true")
    args = p.parse_args()
    if not args.collate:
        active = []
        for i in range(PILOTS + NBLOCK):
            if i < PILOTS:
                active.append(NBLOCK + i)
            if i < NBLOCK:
                active.append(i)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for v in pool.map(run_shard, active):
                print(v, flush=True)
    complete()
