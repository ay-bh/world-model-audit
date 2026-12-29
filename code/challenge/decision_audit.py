"""Bound decision loss and trajectory error using the same CartPole log and bits."""

from pathlib import Path
import csv, sys, importlib.util
import numpy as np

HERE = Path(__file__).resolve().parent
src = importlib.util.spec_from_file_location("two_decisions", HERE / "pole_audit.py")
audit = importlib.util.module_from_spec(src)
src.loader.exec_module(audit)
P, N, K, NB = audit.P, audit.N, audit.K, audit.NB


def options(p, q, g):
    s = p.reshape(NB, 8, 2, 2)[:, :, :, 1].argmax(-1)
    d = q.reshape(NB, 8, 2, 2)[:, :, :, 1].argmax(-1)
    full = g.reshape(NB, 8, 2, 2)
    prop = full[:, :, :, 0]
    prop = prop / prop.sum(-1, keepdims=True)
    b = np.arange(2)[None, None, :, None]
    y = np.arange(2)[None, None, None, :]
    # On disagreement, count success under the pilot action or failure under the model action.
    response = np.where(b == s[:, :, None, None], y, 1 - y)
    same = (s == d)[:, :, None, None]
    score = np.where(same, 2.0, 1.0 + response / prop[:, :, :, None])
    assert score.min() >= 1 and score.max() <= 5 + 1.0e-12
    return s, d, prop, score.reshape(NB, 32)


def score(pay, cost, g, idx, bit, mass, kind, target, span, scale):
    t = audit.edges()
    upper = t[np.searchsorted(t, g)]
    base = pay * g / upper - cost[:, None]
    nlog = audit.base_log(base, mass, span)
    mean = (base * mass).sum() / N
    marked = idx[:K]
    v = g.ravel()[marked]
    w = pay.ravel()[marked]
    # A charge requires fitted product <= threshold < true product.
    cross = bit & (v <= t[:-1]) & (w > 0.0)
    assert not cross[0]
    z = np.zeros(K)
    z[cross] = K * w[cross] * v[cross] * (1.0 / t[:-1][cross] - 1.0 / t[1:][cross])
    b = scale * (K * max((1.0 - t[:-1] / t[1:])[t[:-1] >= 0.05]) + 1.0e-9)
    output = []
    for risk in (0.05 / 3, 0.05 / 144):
        lb = audit.lower(nlog, risk / 2, span)
        pen = audit.debit(z, b, risk / 2)
        width = 2.0 if target == "trajectory" else 5.0
        h = mean - width * np.sqrt(np.log(2.0 / risk) / (2.0 * N))
        p = -2 * b * np.expm1((np.log(risk / 2.0) + np.log1p(-z / (2 * b)).sum()) / K)
        output.append(
            dict(
                kind=kind,
                target=target,
                risk=risk,
                base=mean,
                raw_debit=z.mean(),
                positive=cross.sum(),
                base_lower=lb,
                penalty=pen,
                lower=max(0.0, lb - pen),
                simple=max(0.0, h - p - 1.0e-7),
            )
        )
    return output


def run(directory, cache):
    f = np.load(directory / "logs.npz")
    assert set(f.files) == {"records", "bits", "x"}
    x, r, bit = f["x"], f["records"], f["bits"]
    assert r.shape == (N + P, 5) and x.shape == (P + N,) and bit.shape == (K,)
    assert bit.dtype == np.bool_ and np.isin(r, [0, 1]).all()
    model = np.load(directory / "models.npz")
    assert set(model.files) == {"q"} and model["q"].shape == (2, NB, 32)
    g = audit.fit(x[:P], r[:P])
    p = audit.rows(x[:P], r[:P], 0, True)
    idx = audit.ids_for(x[P:], r[P:], 0)
    counts = np.bincount(idx, minlength=NB * 32).reshape(NB, 32)
    results = []
    for hist, kind in enumerate(("reduced", "history")):
        q = model["q"][hist]
        f = p > q
        price = (f * q * g).sum(1)
        results.extend(score(f, price, g, idx, bit, counts, kind, "trajectory", 1.0, 1.0))
        *_, values = options(p, q, g)
        results.extend(
            score(values, np.full(NB, 2.0), g, idx, bit, counts, kind, "decision", 2.0, 5.0)
        )
    with (directory / "decision.csv").open("w", newline="") as file:
        w = csv.DictWriter(file, fieldnames=list(results[0]))
        w.writeheader()
        w.writerows(results)
    if cache:
        np.savez(directory / "fits.npz", p=p, g=g)


if __name__ == "__main__":
    run(HERE, "--cache" in sys.argv)
