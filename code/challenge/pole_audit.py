"""Bound trajectory error for fixed CartPole models using logs and comparison bits."""

from pathlib import Path
import numpy as np
import csv, sys

P = 65536
N = 262144
K = 4096
NB = 64
SEEN = np.array([16, 8, 4, 2, 1])
STAKES = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])
REVERSE = np.array([0.10, 0.25, 0.5, 0.75, 0.95, 0.9999])
BUDGETS = (256, 512, 1024, 2048, 4096)


def interval(x):
    assert np.max(abs(x)) <= 0.06
    return (NB * (x + 0.06) / 0.12).astype(int).clip(0, NB - 1)


def conditional_rate(key, y, n):
    tot = np.bincount(key, minlength=n)
    yes = np.bincount(key, weights=y, minlength=n)
    return (yes + 0.5) / (tot + 1.0)


def pair(v):
    return np.stack([1.0 - v, v], -1)


def rows(x, r, target, history):
    h, a, o, b, y = r[:, [0, 1, 2, 3, 4 + target]].astype(np.int64).T
    i = interval(x)
    initial = (h.sum() + 0.5) / (len(h) + 1.0)
    key = i * 4 + 2 * h + a
    angle = conditional_rate(key, o, NB * 4).reshape(NB, 2, 2)
    prefix = pair(np.array(initial))[None, :, None, None] * pair(angle)
    if history:
        yy = conditional_rate(key * 4 + 2 * o + b, y, NB * 16).reshape(NB, 2, 2, 2, 2)
    else:
        # The reduced model uses only the last report and action for the outcome.
        yy = conditional_rate(o * 2 + b, y, 4).reshape(1, 1, 1, 2, 2)
    return (prefix[..., None, None] * pair(yy)).reshape(NB, -1)


def fit(x, r):
    h, a, o, b = r[:, :4].astype(np.int64).T
    sign = np.arange(NB) // (NB // 2)
    u = conditional_rate(2 * (x >= 0).astype(int) + h, a, 4).reshape(2, 2)
    w = conditional_rate(o, b, 2)
    pa = pair(u[sign].clip(0.25, 0.75))[:, :, :, None, None, None]
    pb = pair(w.clip(0.25, 0.75))[None, None, None, :, :, None]
    v = np.broadcast_to(pa * pb, (NB, 2, 2, 2, 2, 2)).reshape(NB, 32)
    assert v.min() >= 0.0625 and v.max() <= 0.5625
    return v


def edges():
    return np.r_[np.arange(K // 16) * (0.05 / (K // 16)), np.geomspace(0.05, 1.0, 15 * K // 16 + 1)]


def base_log(s, count, b=1.0):
    assert np.min(s) >= -b - 1.0e-10 and np.sum(count) == N
    return np.array([(np.log1p(s * u / b) * count).sum() for u in STAKES])


def lower(t, risk, b=1.0):
    return ((np.expm1((t + np.log(risk / len(t))) / N) * b) / STAKES).max() - 1.0e-7


def debit(z, b, risk):
    assert 0.0 <= np.min(z) and z.max() <= b + 1.0e-12
    v = REVERSE / b
    logs = (np.log1p(-v[:, None] * z).sum(1) + np.log(risk / len(v))) / len(z)
    return min(b, np.min(-np.expm1(logs) / v))


def assess(pilot, q, g, idx, bit, counts, objective, kind):
    event = pilot > q
    price = (event * q * g).sum(1)
    out = []
    for k in BUDGETS:
        step = K // k
        t = edges()[::step]
        base = event * g / t[np.searchsorted(t, g)] - price[:, None]
        E = base_log(base, counts)
        mean = (base * counts).sum() / N
        # Take the same stride through runs and bits as through the grid.
        ids = idx[:K:step]
        G = g.ravel()[ids]
        hit = event.ravel()[ids]
        keep = (G <= t[:-1]) & bit[::step] & hit
        assert not keep[0]
        z = np.zeros(k)
        z[keep] = k * G[keep] * (1 / t[:-1][keep] - 1 / t[1:][keep])
        b = k * max((1.0 - t[:-1] / t[1:])[t[:-1] >= 0.05]) + 1.0e-9
        for rho in (0.01, 0.05 / 484):
            lb = lower(E, rho / 2)
            penalty = debit(z, b, rho / 2)
            h = mean - np.sqrt(2.0 * np.log(2.0 / rho) / N)
            hpen = -2 * b * np.expm1((np.log(rho / 2.0) + np.log1p(-z / (2 * b)).sum()) / k)
            out.append(
                dict(
                    objective=objective,
                    kind=kind,
                    k=k,
                    risk=rho,
                    base=mean,
                    charge=z.mean(),
                    positive=keep.sum(),
                    penalty=penalty,
                    ordinary=lb,
                    lower=max(0.0, lb - penalty),
                    simple=max(0.0, h - hpen - 1.0e-7),
                )
            )
    return out


def load_inputs(where):
    d = np.load(where / "logs.npz")
    assert set(d.files) == {"x", "records", "bits"}
    x, r, v = d["x"], d["records"], d["bits"]
    assert r.shape == (N + P, 6) and x.shape == (N + P,) and v.shape == (K,)
    assert np.isin(r, [0, 1]).all() and v.dtype == np.bool_
    mod = np.load(where / "models.npz")
    q = mod["q"]
    assert set(mod.files) == {"q"} and q.shape == (2, 2, NB, 32)
    assert np.min(q) >= 0.0
    return x, r, v, q


def ids_for(x, r, t):
    return 32 * interval(x) + r[:, [0, 1, 2, 3, 4 + t]].astype(np.int64) @ SEEN


def run(where, cache=False):
    x, r, v, q = load_inputs(where)
    g = fit(x[:P], r[:P])
    results = []
    fits = []
    for target, objective in enumerate(["center", "survive"]):
        pilot = rows(x[:P], r[:P], target, True)
        fits.append(pilot)
        idx = ids_for(x[P:], r[P:], target)
        counts = np.bincount(idx, minlength=NB * 32).reshape(NB, 32)
        for memory, kind in enumerate(["reduced", "history"]):
            results.extend(assess(pilot, q[target, memory], g, idx, v, counts, objective, kind))
    with (where / "audit.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(results[0]))
        w.writeheader()
        w.writerows(results)
    if cache:
        np.savez(where / "fits.npz", p=np.stack(fits), g=g)


if __name__ == "__main__":
    run(Path(__file__).resolve().parent, "--cache" in sys.argv)
