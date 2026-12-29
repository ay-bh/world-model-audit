"""Audit robot trajectories using logged actions and sampled model replies."""

import argparse
from pathlib import Path
import tempfile
import numpy as np
from scipy.special import logsumexp
from backend import compile_solver, evaluate, save
from segments import read, TASKS, OUT, J
from history_tree import empirical, histories, fit_pilot, joint, tv, A, K, behavior, frequencies
from rules import variants, TEMPS

GRID = np.arange(1, 100) / 100.0


FAMILY = 2048
UNION = 2 * 16 * 8
LAM = np.array([0.01, 0.025, 0.05, 0.1, 0.2, 0.4, 0.8, 1.0])
SEED = 42930871


def mixture_lower(ep_score, risk):
    base = 1.0 - LAM[:, None]
    v = LAM[:, None] * ep_score
    left, right = 0.0, 1.0
    # The mixture is nonincreasing in the proposed mean, so we can bisect.
    target = np.log(len(LAM) / risk)
    for _ in range(48):
        mid = 0.5 * (left + right)
        with np.errstate(divide="ignore"):
            value = logsumexp(np.log(base + v / mid).sum(1))
        if value >= target:
            left = mid
        else:
            right = mid
    return left


def grid_gain(weights, x, product):
    order = np.argsort(x)
    v = x[order]
    u = weights[order]
    c = np.r_[0.0, np.cumsum(u)]
    if product:
        b = np.r_[0.0, np.cumsum(u * v)]
        j = np.searchsorted(v, 1 / GRID, side="right")
        return 1.0 - c[j] + GRID * (b[j] - 1.0)
    return c[np.searchsorted(v, GRID, side="right")] - GRID


def design_split(task, size):
    x, ep, weights = read(task, "pilot")
    if size != 0:
        ix = np.unique(ep, return_index=True)[1]
        keep = ep <= -1
        for i in np.argsort(ix)[:size]:
            keep |= ep == i
        x, ep, weights = x[keep], ep[keep], weights[keep]
        weights = weights / weights.sum()
    return x, ep, weights


def trial(run, task, rep, m=4, depth=2, g=128, size=0, refit=False, cap=0, only=False, null=False):
    tape, episode, w = read(task, "test")
    pilot, pe, pw = design_split(task, size)
    ne = len(set(episode))
    h, y, l = histories(tape)
    p, mu, a = empirical(tape, w)
    real = joint(p, mu)
    models = np.load(OUT / f"{task}-{'refit' if refit else 'models'}.npz")
    methods = list(zip(models["name"], models["q"]))
    if cap:
        methods = methods[:cap]
    if null:
        methods = [("census_null", p)]
    radius = np.sqrt(0.5 * np.log(FAMILY / 0.05) * np.square(w).sum())
    simultaneous = np.sqrt(0.5 * np.log(UNION * FAMILY / 0.05) * np.square(w).sum())
    assert 20 * len(GRID) + 1 <= FAMILY
    for j, (tag, q) in enumerate(methods):

        def seed(i):
            return [SEED, list(TASKS).index(task), rep, j, i, int(refit), int(null)]

        def rng(i):
            return np.random.default_rng(seed(i))

        r, s, b = fit_pilot(pilot, q, seed(1), depth, weights=pw * len(pilot))
        hits = np.asarray(rng(2).binomial(m, q[h]), dtype=np.int32)
        u = rng(3).random(len(h))
        z = evaluate(run, r, s, b, m, grid=g, depth=depth, data=(h, y, hits, u))
        price, power = z[0], z[1]
        score = (z[4:] <= price).astype(float)
        ep_val = np.bincount(episode, score) / np.bincount(episode)
        deficit = 1.0 - ep_val
        assert np.isclose(ep_val.mean(), w @ score)
        signed = ep_val.mean() - price
        lower = mixture_lower(ep_val, 0.05)
        paired = mixture_lower(ep_val, 0.05 / UNION)
        true = tv(real, joint(q, mu))
        plug = tv(joint(r, b), joint(s, b))
        ce = -np.sum(w[:, None] * np.log(np.where(y, q[h], 1.0 - q[h]))) / J

        local = np.sign(r[h] - s[h]) * (y - hits / m)
        simple = (local.mean(1) @ w) / 2
        rec = dict(
            task=task,
            model=tag,
            rep=rep,
            m=m,
            depth=depth,
            g=g,
            size=size,
            refit=int(refit),
            n=len(tape),
            ne=ne,
            pilot=len(pilot),
            pilot_ep=len(set(pe)),
            tv=true,
            ce=ce,
            plug=plug,
            price=price,
            pred=power,
            raw=signed,
            radius=radius,
            lower=max(0.0, signed - radius),
            joint=max(0.0, signed - simultaneous),
            family=FAMILY,
            union=UNION,
            allradius=simultaneous,
            episode_sd=ep_val.std(ddof=1),
            episode_lower=max(0.0, lower - price),
            episode_all=max(0.0, paired - price),
            local=simple,
            local_lower=max(0.0, simple - np.sqrt(0.25 / m) * radius),
        )
        if not only:

            def report(name, v):
                assert np.isfinite(v).all() and v.min() >= -1.0e-10
                if not name.startswith("product"):
                    assert v.max() <= 1.0 + 1.0e-10
                vals = grid_gain(w, v, name.startswith("product"))
                a = int(vals.argmax())
                rec[name + "_raw"] = vals[a]
                rec[name + "_price"] = GRID[a]
                rec[name] = max(0.0, vals[a] - radius)

            report("rank", z[4:])
            names = []
            for name, v in variants(r, s, b, h, y, hits, u, m, rng(4), depth):
                report(name, v)
                names.append(name)
            assert len(names) == 19
            for label in ("product", "boost"):
                named = max((f"{label}{t:g}" for t in TEMPS), key=lambda n: rec[n + "_raw"])
                for tail in ("_raw", "_price", ""):
                    rec[label + tail] = rec[named + tail]
                rec[label + "_temp"] = named[len(label) :]
        print(
            task,
            tag,
            rep,
            *[round(rec[k], 4) for k in ("tv", "price", "pred", "raw", "joint", "episode_lower")],
            flush=True,
        )
        yield rec


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("task", choices=list(TASKS))
    for name, x in [
        ("m", 4),
        ("depth", 2),
        ("g", 128),
        ("size", 0),
        ("cap", 0),
        ("first", 0),
        ("count", 8),
    ]:
        cli.add_argument("--" + name, type=int, default=x)
    for kind in ("refit", "only", "null"):
        cli.add_argument("--" + kind, action="store_true")
    args = cli.parse_args()
    kwargs = vars(args).copy()
    count = kwargs.pop("count")
    first = kwargs.pop("first")
    if kwargs["refit"] and kwargs["null"]:
        raise ValueError("Select only one diagnostic.")
    tag = "-".join(str(int(k)) if type(k) == bool else str(k) for k in kwargs.values())
    with tempfile.TemporaryDirectory() as tmp:
        run = compile_solver(tmp)
        for rep in range(first, first + count):
            save(trial(run, rep=rep, **kwargs), OUT / f"audit-{tag}-{rep}.csv")
