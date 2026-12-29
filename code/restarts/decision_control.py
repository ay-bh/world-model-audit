"""Compare the power of single runs, paired runs and extra controller information."""

import numpy as np
from scipy.stats import beta
from scipy.special import betaincinv
from itertools import product
import pandas as pd
from pathlib import Path
from collections import defaultdict

OUT = Path(__file__).resolve().parents[2] / "results" / "restarts"
OUT.mkdir(exist_ok=True, parents=True)
SEED = 801182
NREP = 8192
TARGET = 0.46
LAM = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])
Q = np.array([0.625, 0.125])
ALL = list(product((0, 1), repeat=3))


def poly(p):
    return np.array([(0.25 * (p[a] if y else 1 - p[a])) for o, a, y in ALL])


def summarize(p, dep=False):
    z = poly(p)
    v = np.abs(z - poly(Q)).sum() / 2
    solo = defaultdict(float)
    pair = defaultdict(float)
    prop = defaultdict(float)
    for (o, a, y), x in zip(ALL, z):
        solo[y - (23 / 88 if a else 5 / 8)] += x

        prop[y - 0.375] += x
        for (op, ap, yp), xp in zip(ALL, z):
            m = (2.0 * (op != o)) if dep else 1.0
            pair[(y + yp) / 2 - 0.625 + 0.5 * (a + ap) * (op != o)] += x * xp * m
    assert all(abs(sum(d.values()) - 1) < 1.0e-10 for d in (solo, pair, prop))
    return v, {
        "single": (solo, -0.625, 1),
        "paired": (pair, -0.625, 2),
        "logged": (prop, -0.875, 1),
    }


def product_lcb(rng, dist, floor, n):
    s = np.array(list(dist))
    probs = np.array(list(dist.values()))
    assert floor <= min(s) + 1.0e-10 and min(probs) >= 0.0
    x = rng.multinomial(n, probs, size=NREP)
    stake = LAM / (-floor)
    logits = x @ np.log1p(s[:, None] * stake[None, :])
    ans = np.expm1((logits + np.log(0.05 / len(stake))) / n) / stake
    return np.maximum(ans.max(-1), 0.0)


def bit_lcb(rng, p, n):
    y = rng.binomial(n, p.mean(), NREP)
    c = rng.binomial(n, 0.5, NREP)
    low = np.where(y > 0, betaincinv(y, n + 1 - y, 0.025), 0.0)
    up = np.where(c < n, betaincinv(c + 1, n - c, 0.975), 1.0)
    return np.maximum(0.0, low - 0.375 - np.sqrt(0.5 * np.maximum(up - 0.5, 0.0)))


def sim():
    rows = []
    cases = dict(
        positive=np.array([0.875, 0.875]),
        matched=Q,
        boundary=np.array([0.835, 0.835]),
        invalid_pair=Q,
    )
    for j, (case, real) in enumerate(cases.items()):
        v, d = summarize(real, case == "invalid_pair")
        for n in (128, 512, 2048, 8192, 32768, 131072, 524288):
            for i, key in enumerate(("single", "paired", "logged", "bit")):
                if case == "invalid_pair" and key != "paired":
                    continue
                rng = np.random.default_rng([SEED, n, j, i])
                if key == "bit":
                    L = bit_lcb(rng, real, n)
                else:
                    dist, lb, units = d[key]
                    L = product_lcb(rng, dist, lb, n // units)
                row = dict(
                    case=case,
                    V=v,
                    budget=n,
                    method=key,
                    simulations=NREP,
                    median=np.median(L),
                    p10=np.quantile(L, 0.1),
                    p90=np.quantile(L, 0.9),
                )
                for name, val in [("reject", TARGET), ("over", v)]:
                    count = int(np.sum(L > val + 1.0e-12))
                    row[name + "_count"] = count
                    row[name] = count / NREP
                    row[name + "_lo"] = beta.ppf(0.025, count, NREP + 1 - count) if count else 0.0
                    row[name + "_hi"] = (
                        beta.ppf(0.975, count + 1, NREP - count) if count < NREP else 1.0
                    )
                rows.append(row)
    return pd.DataFrame(rows)


if __name__ == "__main__":
    x = sim()
    x.to_csv(OUT / "decision-control.csv", index=False)
    print(
        x.query("budget==8192")[
            ["case", "method", "median", "reject", "reject_lo", "over", "over_hi"]
        ]
        .round(5)
        .to_string(index=False)
    )
    print("Power at fixed tolerance by run count")
    print(
        x.query('case=="positive"')
        .pivot_table(index="budget", columns="method", values="reject")
        .round(4)
    )
    print("max excess vs V, valid cases", x.query('case!="invalid_pair"').over.max())
