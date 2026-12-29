"""Score FetchPush logs when only some runs carry a comparison bit."""

from pathlib import Path
import csv, sys, importlib.util
import numpy as np

BASE = Path(__file__).resolve().parent
s = importlib.util.spec_from_file_location("network_tools", BASE / "only_bit.py")
net = importlib.util.module_from_spec(s)
s.loader.exec_module(net)
TRAIN = 65536
N = 262144
K = 4096
WIDTH = 0.05


def grid():
    m = K // 16
    return np.r_[np.arange(m) * (WIDTH / m), np.geomspace(WIDTH, 1.0, K - m + 1)]


def policy(x, rec, with_interaction):
    v = (
        2.0
        * (
            (x - np.array([0.101, -0.012, 0.095]))
            / (np.array([0.119, 0.012, 0.135]) - [0.101, -0.012, 0.095])
        )
        - 1.0
    )
    X = np.column_stack([np.ones(len(x)), v])
    if with_interaction:
        X = np.column_stack([X, v[:, 0] * v[:, 1]])
    design = np.column_stack([X[:TRAIN], rec[:TRAIN, 0]])
    a = np.linalg.lstsq(design, rec[:TRAIN, 1], rcond=None)[0]
    return (X[TRAIN:] @ a[:-1])[:, None] + np.arange(2) * a[-1]


def estimate_one(t, stored, surr, hit, price, risk):
    k = len(stored)
    hi = t[np.searchsorted(t, surr, side="left")]
    x = hit * surr / hi - price
    m = surr[:k]
    active = (m <= t[:-1]) & stored & hit[:k]
    i = np.flatnonzero(active)
    assert not np.any(i == 0)
    loss = k * m[i] * (t[i + 1] - t[i]) / (t[i] * t[i + 1])
    floor = 1.0e-9 + k * float(np.max((1.0 - t[:-1] / t[1:])[t[:-1] >= WIDTH]))
    assert (loss >= 0.0).all() and (loss <= floor).all()
    lam = np.array([0.1, 0.25, 0.50, 0.75, 0.95, 0.9999]) / floor

    v = (np.log(risk / (2.0 * len(lam))) + np.log1p(-lam[:, None] * loss).sum(1)) / k
    upper = min(floor, np.min(-np.expm1(v) / lam))
    lb = net.lower(x, 1.0, risk / 2.0)
    return dict(
        base_mean=x.mean(),
        base_lower=lb,
        active=len(i),
        debit_mean=loss.sum() / k,
        range_limit=floor,
        penalty=upper,
        lower=max(0.0, lb - upper),
    )


def evaluate(p):
    net.FIT_SEED = 812729764 + 290 + p
    record = np.load(BASE / "ordinary.npz", allow_pickle=False)
    assert set(record.files) == {"x", "records", "bit"}
    x = record["x"]
    rec = record["records"].astype(int)
    stored = record["bit"]
    assert x.shape == (TRAIN + N, 3) and rec.shape == (TRAIN + N, 5) and stored.shape == (K,)
    assert np.isin(rec, [0, 1]).all() and stored.dtype == np.bool_
    X = net.inputs(x)
    q = net.model(X[TRAIN:])
    ols = policy(x, rec, False)
    interaction = policy(x, rec, True)
    if "--cache" in sys.argv:
        np.savez(BASE / "budget-model.npz", q=q, linear=ols, interaction=interaction)
    o, a = rec[TRAIN:, :2].T
    ix = np.arange(N)
    results = []
    for d, cm in enumerate([0, -3, -4]):
        pfit, neural = net.pilot(
            X[:TRAIN], X[TRAIN:], rec[:TRAIN, 0], rec[:TRAIN, 1], rec[:TRAIN, 2 + d]
        )
        if "--cache" in sys.argv:
            np.savez(BASE / f"budget-fit-{d}.npz", p=pfit, gamma=neural)
        y = rec[TRAIN:, 2 + d]
        e = pfit > q
        hit = e[ix, o, a, y]
        for name, u in [("linear", ols), ("interaction", interaction), ("neural", neural)]:
            g = u.clip(0.05, 0.95)
            price = (e * q * net.dist(g)[:, :, :, None]).sum((1, 2, 3))
            surr = np.where(a, g[ix, o], 1.0 - g[ix, o])
            for k in (256, 512, 1024, 2048, 4096):
                step = K // k
                t = grid()[::step]
                used = stored[::step]

                # Put inspected paths first in bit order. All N enter the base mean.
                marked = np.arange(0, K, step)
                order = np.r_[marked, np.flatnonzero(np.bincount(marked, minlength=N) == 0)]
                for risk in (0.025, 0.05 / 96):
                    r = estimate_one(t, used, surr[order], hit[order], price[order], risk)
                    results.append(dict(policy=p, shift_cm=cm, rule=name, k=k, risk=risk, **r))
                    if k == K and name == "linear" and risk == 0.025:
                        print(p, cm, round(r["lower"], 6), flush=True)
    with (BASE / "budget.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(results[0]))
        w.writeheader()
        w.writerows(results)


if __name__ == "__main__":
    ident = int(sys.argv[1])
    assert ident in (0, 1)
    evaluate(ident)
