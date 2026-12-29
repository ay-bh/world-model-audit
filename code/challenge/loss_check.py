"""Check how fitting and rounding affect the audit score on finite trees."""

from pathlib import Path
import numpy as np
import csv

ROOT = Path(__file__).resolve().parents[2] / "results" / "challenge"


def mix(r, shape):
    z = r.beta(0.65, 0.65, shape)
    z = np.where(r.uniform(size=shape) < 0.22, np.round(z), z)
    return np.stack([1.0 - z, z], axis=-1)


def sample(r, n, nodes):
    s = np.ones((n, 1))
    a = np.ones_like(s)
    for role in nodes:
        row = mix(r, s.shape)
        t, u = (s, a) if role == 0 else (a, s)
        t = (t[:, :, None] * row).reshape(n, -1)
        u = u.repeat(2, axis=1)
        s, a = (t, u) if role == 0 else (u, t)
    return s, a


def discrepancy(a, b):
    return 0.5 * np.abs(a - b).sum(1)


def validate(horizon, n, r):
    nodes = [0, 0] + [1, 0] * horizon
    p, d = sample(r, n, nodes)
    q, _ = sample(r, n, nodes)
    phat, g = sample(r, n, nodes)

    q[::7] = p[::7]
    g[::11] = d[::11]
    phat[::13] = p[::13]
    f = (phat > q).astype(float)
    for s, a in ((p, d), (p, g), (q, d), (q, g), (phat, g)):
        assert np.allclose((s * a).sum(1), 1.0, atol=1.0e-12, rtol=0.0)
    assert np.allclose(p.sum(1), 2**horizon)
    v = discrepancy(p * d, q * d)
    tau = discrepancy(p * d, p * g)
    delta = discrepancy(p * d, phat * g)
    assert (tau <= 2 * horizon * delta + 1.0e-12).all()
    common = np.minimum(d, g)
    opt = np.maximum(p - q, 0.0)
    wrong = opt - f * (p - q)
    regret = (wrong * g).sum(1)
    assert (regret <= 2 * (tau + delta) + 1.0e-12).all()
    k = 31
    t = np.r_[0.0, np.sort(r.uniform(size=k - 1)), 1.0]
    mesh = np.diff(t).max()
    td = t[np.searchsorted(t, d)]
    tg = t[np.searchsorted(t, g)]
    den = np.maximum(td, tg)
    adj = np.divide(g, den, out=np.zeros_like(g), where=den > 0.0)
    base = np.divide(g, tg, out=np.zeros_like(g), where=tg > 0.0)
    pay = (q * g * f).sum(1)
    charge = np.zeros(n)
    for left, right in zip(t[1:-1], t[2:]):
        charge += ((d > left) * (g <= left) * d * p * g * (1 / left - 1 / right) * f).sum(1)
    j = (f * d * p * adj).sum(1) - pay
    err = abs(j - ((p * d * f * base).sum(1) - pay - charge))
    a = (common * wrong).sum(1)
    b = (np.maximum(d - g, 0) * opt + np.maximum(g - d, 0) * f * q).sum(1)
    c = ((common - d * adj) * p * f).sum(1)
    test = abs(v - j - a - b - c)
    assert np.maximum(test, err).max() < 1.0e-11 and min(a.min(), b.min(), c.min()) >= -1.0e-12
    assert np.max(a + b - regret - 2 * tau) < 1.0e-12
    assert np.max(c - 2**horizon * mesh) < 1.0e-12
    assert np.max(charge - tau - 2**horizon * mesh) < 1.0e-12
    return [
        horizon,
        n,
        p.shape[1],
        int(((d == 0) | (g == 0)).sum()),
        int((p == q).sum()),
        float(err.max()),
        float(test.max()),
    ]


if __name__ == "__main__":
    ROOT.mkdir(exist_ok=True, parents=True)
    r = np.random.default_rng(7781327)
    with (ROOT / "loss-check.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "actions",
                "worlds",
                "leaves",
                "zero_actions",
                "ties",
                "max_debit_error",
                "max_identity_error",
            ]
        )
        for h, n in [(1, 4096), (2, 4096), (3, 2048), (4, 512), (5, 128)]:
            out = validate(h, n, r)
            w.writerow(out)
            print(out)
