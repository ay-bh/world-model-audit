"""Recompute ordinary-log bounds for the first reduced CartPole fit."""

from pathlib import Path
import sys, math
import numpy as np
import scipy.stats as stats
import pandas as pd
from scipy.optimize import brentq

base = Path(sys.argv[1]) / "results/challenge/decisions/primary"
root = Path(__file__).resolve().parents[2] / "results/revision/ordinary"
f = np.load(base / "logs.npz")
M = 65536
x = f["x"]
H, A, O, B, Y = f["records"].astype(int).T
q = np.load(base / "models.npz")["q"][0].reshape(64, 2, 2, 2, 2, 2)
i = np.searchsorted(np.linspace(-0.06, 0.06, 65)[1:-1], x)


def pilot(z, *prefix):
    cells = np.full(tuple(p for k, p in prefix) + (2,), 0.5)
    np.add.at(cells, tuple(k[:M] for k, p in prefix) + (z[:M],), 1)
    return cells / cells.sum(-1, keepdims=True)


h0 = pilot(H)
o0 = pilot(O, (i, 64), (H, 2), (A, 2))
y0 = pilot(Y, (i, 64), (H, 2), (A, 2), (O, 2), (B, 2))
event = h0[None, :, None, None, None, None] * o0[:, :, :, :, None, None] * y0 > q
s = y0[i, H, A, O, :, 1].argmax(1)
d = q[i, H, A, O, :, 1].argmax(1)
z, i, h, a, o, b, y, s, d = [k[M:] for k in (x, i, H, A, O, B, Y, s, d)]
N = len(z)
assert N == 262144
table = pd.read_csv(root / "bounds.csv").query('run==0 and model=="reduced"')
detail = pd.read_csv(root / "details.csv").query('run==0 and model=="reduced"')
largest = 0.0


def eq(x, v):
    global largest
    assert abs(x - v) < 2e-10, (x, v)
    largest = max(largest, abs(x - v))


for r in table.itertuples():
    rho = r.risk

    def low(n, k):
        if k == 0:
            return 0.0
        return max(
            0.0,
            brentq(lambda p: stats.binom.sf(k - 1, n, p) - rho / 24, 0.0, 1.0, xtol=1e-15)
            - 1.0e-12,
        )

    def interval(cond, obs):
        arr = obs[cond]
        return low(len(arr), arr.sum()), 1 - low(len(arr), len(arr) - arr.sum())

    late = [interval(o == oo, b) for oo in range(2)]
    early = {
        (ss, hh): interval(((z >= 0) == ss) & (h == hh), a) for ss in range(2) for hh in range(2)
    }
    prices = []
    for j in range(64):
        t = 0.0
        for hh in range(2):
            partial = []
            for aa in range(2):
                p = 0.0
                for oo in range(2):
                    qb = q[j, hh, aa, oo] * event[j, hh, aa, oo]
                    p += max(np.sum(qb * np.array([[1 - e], [e]])) for e in late[oo])
                partial.append(p)
            t += max(partial[0] * (1 - e) + partial[1] * e for e in early[(int(j >= 32), hh)])
        prices.append(t)
    observed = event[i, h, a, o, b, y]
    tv = max(
        0.0, (observed - np.array(prices)[i]).mean() - math.sqrt(2 * math.log(2 / rho) / N) - 1e-9
    )
    eq(tv, r.tv_known_inputs)
    print("Direct tree", r.level, "TV", tv)
    raw = 0.0
    signedvar = 0.0
    for oo in range(2):
        for cand in range(2):
            use = (s != d) & (o == oo) & (s == cand)
            if not use.any():
                continue
            y1 = y[use & (s == b)]
            y2 = y[use & (d == b)]
            assert len(y1) > 0 and len(y2) > 0
            raw += np.mean(use) * (y1.mean() - y2.mean())
            signedvar += np.mean(use) ** 2 * (len(y1) + len(y2)) / (len(y1) * len(y2))
    err = math.sqrt(0.5 * math.log(2 / rho)) * (math.sqrt(signedvar) + 1 / math.sqrt(N))
    eq(raw - err - 1.0e-9, r.decision_report)
    print("Direct groups", r.level, "decision", raw - err - 1.0e-9)

    subset = detail[(detail.level == r.level) & (detail.bins > 0)]
    dat = pd.DataFrame(dict(h=h, a=a, o=o, d=d, arm=(s == b).astype(int), z=z, y=y))[s != d]
    for k, lines in subset.groupby("bins"):
        dat["angle"] = np.searchsorted(np.linspace(-0.06, 0.06, k + 1)[1:-1], dat.z)
        g = (
            dat.groupby(["h", "a", "o", "d", "angle", "arm"])
            .y.agg(["size", "mean"])
            .unstack()
            .dropna()
        )
        m, t = g["size"][1].to_numpy(), g["size"][0].to_numpy()
        effect = (g["mean"][1] - g["mean"][0]).to_numpy()
        lower = stats.beta.ppf(rho / (18 * 32 * k), m, t + 1) - 1e-12
        other = stats.beta.ppf(rho / (18 * 32 * k), t, m + 1) - 1e-12
        hi = np.maximum(0, np.minimum(lower, other))
        w = (m + t) / N
        for row in lines.itertuples():
            with np.errstate(divide="ignore"):
                bias = (
                    np.zeros_like(hi)
                    if not row.slope
                    else 0.25 * min(row.slope / k, 1) / (hi * (1 - hi))
                )
            keep = bias < 1
            raw = np.dot(w[keep], (effect - bias)[keep])
            v = ((m + t) ** 3 / (m * t))[keep].sum() / N**2
            margin = np.sqrt(0.5 * np.log(18 / rho)) * (np.sqrt(v) + N ** (-0.5))
            eq(max(raw - margin - 1e-9, 0), row.bound)
print("Largest discrepancy", largest)
rng = np.random.default_rng(68002)
worst = 0.0
for _ in range(20):
    w = rng.dirichlet(np.ones(16), size=5000)
    e, vs, vd = rng.uniform(0, 1, (3, *w.shape))
    avg = lambda p: (p * w).sum(1)
    prob = avg(e)
    observed = avg(e * vs) / prob - avg((1 - e) * vd) / (1 - prob)
    bias = np.ptp(e, 1) / (4 * prob * (1 - prob))
    assert (observed - bias <= avg(vs - vd) + 1e-13).all()
    worst = max(worst, ((observed - avg(vs - vd)) / bias).max())
print("100000 heterogeneous finite groups passed, largest fraction of bias allowance", worst)
