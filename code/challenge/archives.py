"""Check robot model rankings under replay and quantify sampling noise."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "authority"))
import numpy as np
import pandas as pd
from scipy.sparse import csr_matrix
from scipy.special import xlogy
from segments import TASKS, read, OUT as INPUT
from history_tree import histories, empirical, frequencies, hierarchy, behavior, joint, A, J, K
from concurrent.futures import ProcessPoolExecutor
import argparse, time

OUT = ROOT / "results" / "challenge"
OUT.mkdir(exist_ok=True, parents=True)
SEED = 8213901
B = 1024
MC = 256


def collapse(codes):
    labels, rev = np.unique(codes, return_inverse=True)
    return csr_matrix(
        (np.ones(len(codes)), (rev, np.arange(len(codes)))), shape=(len(labels), len(codes))
    ), rev


class Paths:
    def __init__(self, index, q):
        self.index = index
        self.x = (index[:, None] // (K ** np.arange(J - 1, -1, -1))) % K
        h, y, k = histories(self.x)
        assert np.array_equal(k, index)
        self.q = np.where(y[None], q[:, h], 1 - q[:, h]).prod(axis=-1)
        self.decisions = [(collapse(s), collapse(s // A)) for s in h.T]
        self.tape = collapse((self.x // 2) @ (A ** np.arange(J - 1, -1, -1)))

    def price(self, z):
        assert len(z.shape) == 2 and np.max(abs(z.sum(1) - 1)) < 1e-8
        pi = np.ones_like(z)

        def group(c):
            sp, idx = c
            return (sp @ z.T).T[:, idx]

        for a, h in self.decisions:
            num = group(a)
            den = group(h)
            pi *= np.divide(num, den, out=np.zeros_like(den), where=den > 0)
        return pi

    def tv(self, z, pi):
        return np.stack([np.maximum(0.0, z - pi * q).sum(-1) for q in self.q], 1)

    def evaluate(self, z):
        pi = self.price(z)
        sp, u = self.tape
        tape = (sp @ z.T).T[:, u]
        v = self.tv(z, pi)
        r = self.tv(z, tape)
        kk = xlogy(z, z).sum(1)
        kl = (kk - xlogy(z, pi).sum(1))[:, None] - z @ np.log(self.q).T
        replay_kl = (kk - xlogy(z, tape).sum(1))[:, None] - z @ np.log(self.q).T
        feedback = (xlogy(z, pi) - xlogy(z, tape)).sum(1)
        assert np.max(abs(replay_kl - kl - feedback[:, None])) < 1e-10
        return v, r, kl, replay_kl, feedback


def trials(task):
    t = time.monotonic()
    x, ep, weight = read(task, "test")
    q = np.load(INPUT / f"{task}-models.npz")
    names = q["name"]
    n = len(np.unique(ep))
    leaf = histories(x)[-1]
    idx, inv = np.unique(leaf, return_inverse=True)
    tab = csr_matrix((weight * n, (inv, ep)), shape=(len(idx), n))
    solver = Paths(idx, q["q"])
    rng = np.random.default_rng([SEED, list(TASKS).index(task)])
    counts = np.vstack([np.ones(n), rng.multinomial(n, np.full(n, 1.0 / n), B)])
    runs = [solver.evaluate((tab @ counts[i : i + 32].T).T / n) for i in range(0, B + 1, 32)]
    v, r, kl, replay_kl, d = map(np.concatenate, zip(*runs))
    actual = pd.read_csv(INPUT / f"{task}-feedback.csv").set_index("model").loc[names]
    for dist, col in [(v, "valid"), (r, "replay"), (kl, "kl"), (replay_kl, "kl_replay")]:
        assert np.max(abs(dist[0] - actual[col].to_numpy())) < 1.0e-8
    assert (kl.argmin(1) == replay_kl.argmin(1)).all()
    i, j = np.triu_indices(len(names), 1)
    dg = v[:, i] - v[:, j]
    dr = r[:, i] - r[:, j]
    left = (dg > 0) & (dr < 0)
    right = (dg < 0) & (dr > 0)
    flipped = left | right
    c = flipped.sum(1)
    other = np.where(left[0], left[1:].mean(0), np.where(right[0], right[1:].mean(0), 0.0))
    winners = v.argmin(1)
    choices = r.argmin(1)
    regret = v[np.arange(B + 1), choices] - v.min(1)
    rows = pd.DataFrame(
        dict(
            task=task,
            first=names[i],
            second=names[j],
            closed_diff=dg[0],
            replay_diff=dr[0],
            inversion=flipped[0],
            same_inversion=other,
            first_better_closed_but_worse_replay=right[1:].mean(0),
            second_better_closed_but_worse_replay=left[1:].mean(0),
        )
    )
    rows.to_csv(OUT / f"{task}-rank-pairs.csv", index=False)
    summary = dict(
        task=task,
        n=n,
        num_pairs=len(i),
        inverted=c[0],
        true_best=names[winners[0]],
        replay_best=names[choices[0]],
        regret=regret[0],
        max_gap=abs(dg[0, flipped[0]]).max(initial=0),
        median_inversions=np.median(c[1:]),
        boot_disagree=(winners[1:] != choices[1:]).mean(),
        boot_mean_regret=regret[1:].mean(),
        stable=(other >= 0.95).sum(),
        stablest=other.max(),
        feedback=d[0],
    )
    print("ranking", task, "seconds", round(time.monotonic() - t, 1), summary, flush=True)
    return summary


def alias(p):
    n = len(p)
    rem = (p / p.sum()) * n
    x = np.arange(n)
    low = list(np.where(rem < 1)[0])
    high = list(np.where(rem >= 1)[0])
    while low and high:
        i = low.pop()
        j = high.pop()
        x[i] = j
        rem[j] -= 1 - rem[i]
        (low if rem[j] < 1 else high).append(j)
    rem[low + high] = 1.0
    prob = (rem + np.bincount(x, weights=1 - rem, minlength=n)) / n
    assert ((0.0 <= rem) & (rem <= 1.0)).all() and np.sum(abs(prob - p)) < 1e-11
    return rem, x


def histograms(weights, p, nrep, seed):
    g = np.random.default_rng(seed)
    r, idx = alias(p)
    for i in range(0, nrep, 16):
        n = min(16, nrep - i)
        hist = np.empty((n, len(p)))
        for k in range(n):
            a = g.integers(len(p), size=len(weights))
            v = np.where(g.random(len(weights)) < r[a], a, idx[a])
            hist[k] = np.bincount(v, weights=weights, minlength=len(p))
        yield hist


def null(task):
    t = time.monotonic()
    x, ep, weight = read(task, "test")
    q = np.load(INPUT / f"{task}-models.npz")
    fit = q["q"][list(q["name"]).index("lag4")]
    mu = empirical(x, weight)[1]
    u, _, w = read(task, "pilot")
    pilot = behavior(frequencies(u, w * len(u))[0], 4)
    archive = pd.read_csv(INPUT / f"{task}-feedback.csv").set_index("model").loc["lag4", "valid"]
    rows = []
    for k, control in enumerate((mu, pilot)):
        z = joint(fit, control)
        supp = np.flatnonzero(z > 0)
        p = z[supp]
        assert abs(p.sum() - 1) < 1e-9

        for multiple in (1, 4, 16):
            for b, samples in enumerate(
                histograms(
                    np.tile(weight, multiple) / multiple,
                    p,
                    MC,
                    [SEED, 34, k, list(TASKS).index(task), multiple],
                )
            ):
                pos = np.flatnonzero(samples.sum(0) > 0)
                data = samples[:, pos]
                solver = Paths(supp[pos], fit[None])
                fitted = solver.tv(data, solver.price(data))[:, 0]
                oracle = np.maximum(0.0, data - p[pos]).sum(-1)
                rows.extend(
                    dict(
                        task=task,
                        law=["archive", "pilot"][k],
                        multiple=multiple,
                        repetition=16 * b + j,
                        nominal_windows=len(x) * multiple,
                        empirical=fixed,
                        known_policy=known,
                        true_tv=0.0,
                        original_archive=archive,
                    )
                    for j, (fixed, known) in enumerate(zip(fitted, oracle))
                )
            print("null", task, k, multiple, round(time.monotonic() - t, 2), flush=True)
    return rows


if __name__ == "__main__":
    c = argparse.ArgumentParser()
    c.add_argument("mode", choices=["ranking", "null", "both"])
    c.add_argument("--jobs", type=int, default=4)
    args = c.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as p:
        if args.mode in ("ranking", "both"):
            s = pd.DataFrame(list(p.map(trials, TASKS)))
            s.to_csv(OUT / "ranking.csv", index=False)
        if args.mode in ("null", "both"):
            z = pd.DataFrame([row for batch in p.map(null, TASKS) for row in batch])
            z.to_csv(OUT / "null-sampling.csv", index=False)
            print(z.groupby(["law", "multiple"])[["empirical", "known_policy"]].median().round(5))
