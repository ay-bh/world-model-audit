"""Compare FetchReach audits across levels of controller access."""

from pathlib import Path
import argparse, csv
import numpy as np
from math import log, sqrt
from reach_tree import RISKS, pilot_fit
from reach_model import DATA
from ordinary import stratified

N = 262144
K = 4096
STAKES = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])
REVERSE = np.array([0.10, 0.25, 0.5, 0.75, 0.95, 0.9999])


def save(path, rows):
    with path.open("w", newline="") as f:
        c = csv.DictWriter(f, fieldnames=list(rows[0]))
        c.writeheader()
        c.writerows(rows)


def lower(v, rho, span):
    assert v.shape == (N,) and np.min(v) >= -span - 1.0e-11
    e = np.array([np.log1p(v * b / span).sum() for b in STAKES])
    return np.max(span * np.expm1((e + np.log(rho / len(STAKES))) / N) / STAKES) - 1.0e-7


def upper(z, rho, b):
    assert z.shape == (K,) and z.min() >= 0 and z.max() <= b
    v = REVERSE / b
    return min(
        b, np.min(-np.expm1((np.log1p(-v[:, None] * z).sum(1) + np.log(rho / len(v))) / K) / v)
    )


def core(path):
    with np.load(path / "validation.npz") as f:
        assert set(f.files) == {"x", "r", "bits"}
        r = f["r"].astype(int)
        bit = f["bits"]
    assert r.shape == (N, 9) and bit.shape == (K,)
    with np.load(path / "blind_tree.npz") as f:
        t = {k: f[k] for k in f.files}
    assert set(t) == {"s", "d", "event", "gamma_price", "worst", "box0", "box1", "q_path"}
    fit = pilot_fit(path)
    choices = r[:, 1:8:2]
    g = fit[np.arange(4), r[:, :8:2]]
    probs = np.where(choices, g, 1.0 - g)
    # The correction uses all four action probabilities. The payoff F uses only the last.
    G = probs.prod(1)
    assert G.min() >= 0.2**4 - 1e-14
    u = probs[:, -1]
    s, d = t["s"], t["d"]
    b, y = r[:, 7], r[:, 8]
    hit = ((s == b) & (y == 1)) | ((d == b) & (y == 0))
    F = np.where(s == d, 2.0, 1.0 + hit / u)
    assert F.max() <= 6.0 + 1.0e-12
    return r, t, bit, G, F


def limited(t, bit, G, F, products=None):
    schedule = np.r_[0.0, np.geomspace(0.2**4, 1.0, K)]
    rows = []
    for name, W, price, b, cap in [
        ("TV", t["event"].astype(float), t["gamma_price"], 1.0, 1.0),
        ("loss", F, 2.0, 2.0, 6.0),
    ]:
        if products is None:
            base = W * G / schedule[np.searchsorted(schedule, G)] - price
            tg = schedule[:-1]
            relevant = (G[:K] <= tg) & bit
            assert not relevant[0]
            z = np.zeros(K)
            z[relevant] = (
                K
                * W[:K][relevant]
                * G[:K][relevant]
                * (1 / tg[relevant] - 1 / schedule[1:][relevant])
            )
            limit = cap * (K * np.max(1 - schedule[1:-1] / schedule[2:]) + 1.0e-9)
            method = "bits"
        else:
            base = W - price
            z = W[:K] * np.maximum(0.0, 1.0 - G[:K] / products)
            limit = cap + 1.0e-9
            method = "products"
        for risk in RISKS:
            L = lower(base, risk / 2, b)
            U = upper(z, risk / 2, limit)
            rows.append(
                dict(
                    method=method,
                    target=name,
                    risk=risk,
                    base=base.mean(),
                    ordinary=L,
                    count=int((z > 0).sum()),
                    correction=z.mean(),
                    cap=limit,
                    correction_upper=U,
                    bound=max(0.0, L - U),
                )
            )
    return rows


def result(name, risk, tv, loss):
    return dict(method=name, risk=risk, TV=max(0.0, tv), loss=max(0.0, loss))


def blind(path):
    r, t, bit, G, F = core(path)
    detail = limited(t, bit, G, F)
    save(path / "reach_bit_detail.csv", detail)
    out = []
    s, d = t["s"], t["d"]
    keep = s != d
    group = (
        N,
        np.zeros(int(keep.sum())),
        r[keep, 6],
        s[keep],
        (r[keep, 7] == s[keep]).astype(int),
        r[keep, 8],
    )
    for i, risk in enumerate(RISKS):
        out.append(result("ordinary", risk, lower(t["event"] - t["worst"], risk, 1.0), 0.0))
        observed = np.mean(t["event"] - t["box" + str(i)])

        loss = stratified(group, risk, classes=4)[0]["bound"]
        out.append(
            result("inputs", risk, observed - sqrt(2.0 * log(2.0 / risk) / N) - 1.0e-9, loss)
        )
        entries = [a["bound"] for a in detail if a["risk"] == risk]
        out.append(result("bits", risk, *entries))
    save(path / "reach_blind.csv", out)
    return out


def controls(path):
    r, t, bit, G, F = core(path)
    with np.load(path / "controller.npz") as data:
        theta = data["theta"]
    assert (theta >= 0.2).all() and (theta <= 0.8).all()
    with np.load(path / "oracle_tree.npz") as f:
        price = f["true_price"]
    with np.load(path / "complete_products.npz") as f:
        products = f["product"]
    cond = theta[r[:, 0:8:2]]
    actual = np.where(r[:, 1:8:2], cond, 1 - cond)
    assert np.array_equal(actual[:K].prod(1), products)
    assert np.array_equal(bit, products > np.r_[0.0, np.geomspace(0.2**4, 1.0, K)[:-1]])
    detail = limited(t, bit, G, F, products)
    save(path / "reach_product_detail.csv", detail)
    s, d = t["s"], t["d"]
    gain = r[:, 8] * ((r[:, 7] == s).astype(float) - (r[:, 7] == d)) / actual[:, -1]
    out = []
    for i, risk in enumerate(RISKS):
        entries = [a["bound"] for a in detail if a["risk"] == risk]
        out.append(result("products", risk, *entries))
        out.append(
            result("full", risk, lower(t["event"] - price, risk, 1.0), lower(gain, risk, 5.0))
        )
    save(path / "reach_controls.csv", out)
    return out


def reference(path):
    with np.load(path / "reference.npz") as f:
        r, alt = f["r"], f["other"]
    with np.load(path / "reference_tree.npz") as f:
        pred, q, d = f["predicted"], f["q_path"], f["d"]
    n = len(alt)
    assert n == 32768
    original = r[:, 8]
    follow = np.where(d == r[:, 7], original, alt)
    optimum = np.maximum(original, alt)
    out = []
    for name, v in [
        ("TV", 1 - q),
        ("loss", optimum - follow),
        ("predicted", pred),
        ("observed", original),
        ("following", follow),
        ("best", optimum),
    ]:
        assert v.min() >= 0 and v.max() <= 1
        for alpha in RISKS:
            half = sqrt(log(2 / alpha) / (2 * n))
            out.append(
                dict(
                    item=name,
                    n=n,
                    risk=alpha,
                    estimate=v.mean(),
                    se=v.std(ddof=1) / sqrt(n),
                    low=max(0.0, v.mean() - half),
                    high=min(1.0, v.mean() + half),
                )
            )
    save(path / "reach_reference.csv", out)
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("mode", choices=["blind", "controls", "reference", "all"])
    cli.add_argument("--data", type=Path, default=DATA)
    a = cli.parse_args()
    for name, func in [("blind", blind), ("controls", controls), ("reference", reference)]:
        if a.mode in ["all", name]:
            for record in func(a.data):
                print(record)
