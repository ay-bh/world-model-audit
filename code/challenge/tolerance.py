"""Check the ordinary-log limits and simulate audit power at a five-point tolerance."""

from pathlib import Path
import numpy as np
import pandas as pd
from collections import defaultdict
from scipy.special import betaincinv
from scipy.stats import beta
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "restarts"))
from decision_control import ALL, NREP, poly, product_lcb
from frontier import solve, law, joint

OUT = Path(__file__).resolve().parents[2] / "results" / "challenge"
OUT.mkdir(exist_ok=True, parents=True)
SEED = 6197734
TARGET = 0.05


def verify_family():
    for u in np.linspace(0.5, 0.99, 21):
        q = law(np.array([0.5]), np.array([[[u, 1.0 - u]] * 2]))[0]
        pi = np.array([[0.5, 0.5]])
        threshold = u * (1 - u) / (2 - u)
        for delta in list(np.linspace(0, 1.0 - u, 19)) + [threshold]:
            z = joint(law(np.array([0.5]), np.array([[[u + delta, 1 - u + delta]] * 2])), pi)[0]
            r, c = solve(z, q, False)
            assert abs(r - delta / (2 * u)) < 1.0e-7
            assert abs(c - max(r, delta - threshold + threshold / (2 * u))) < 1.0e-7
    print("420 LP checks passed")


def distributions(delta, u=0.8, broken=False):
    q = np.array([u, 1 - u])
    w = poly(q + delta)
    price = 0.5
    a, b, c, d = [defaultdict(float) for _ in range(4)]
    for (o, i, y), p in zip(ALL, w):
        a[y * (1.0 if i else (1.0 - u) / u) - (1.0 - u)] += p

        c[y - price] += p

        d[y - price] += p
        for (oo, j, yy), pp in zip(ALL, w):
            b[(y + yy) / 2 - u + (2 * u - 1) * (i + j) * (o != oo)] += (
                p * pp * (2 * (o != oo) if broken else 1.0)
            )
    for dist, expect in zip(
        (a, b, c, d), (delta / (2 * u), delta + (u - 0.5) * broken, delta, delta)
    ):
        assert abs(sum(dist.values()) - 1) < 1e-10
        assert abs(sum(z * v for z, v in dist.items()) - expect) < 1e-10
    return {
        "single": (a, -(1.0 - u), 1),
        "paired": (b, -u, 2),
        "logged": (c, -1.0, 1),
        "recalibrated": (d, -0.5, 1),
    }


def simulate():
    out = []
    for h, (which, delta) in enumerate(
        [("matched", 0.0), ("boundary", 0.05), ("positive", 0.07), ("invalid_pair", 0.0)]
    ):
        dist = distributions(delta, broken=which == "invalid_pair")
        for n in (128, 512, 2048, 8192, 32768, 131072, 524288):
            for j, method in enumerate(["single", "paired", "logged", "bit", "recalibrated"]):
                if h == 3 and method != "paired":
                    continue
                rng = np.random.default_rng([SEED, h, n, 2 if j == 4 else j])
                if method == "bit":
                    a = rng.binomial(n, 0.5 + delta, NREP)
                    b = rng.binomial(n, 0.5, NREP)
                    lo = betaincinv(np.maximum(1, a), n + 1 - a, 0.025)
                    hi = betaincinv(b + 1, np.maximum(1, n - b), 0.975)
                    lo[a == 0] = 0.0
                    hi[b == n] = 1.0
                    L = np.maximum(0.0, lo - 0.5 - np.sqrt(0.5 * np.maximum(hi - 0.5, 0.0)))
                else:
                    z, floor, cost = dist[method]
                    L = product_lcb(rng, z, floor, n // cost)
                r = dict(
                    case=which,
                    V=delta,
                    budget=n,
                    method=method,
                    simulations=NREP,
                    median=np.median(L),
                )
                for label, x in [("reject", TARGET), ("over", delta)]:
                    u = int(np.sum(L > x + 1e-12))
                    r.update(
                        {
                            label + "_count": u,
                            label: u / NREP,
                            label + "_lo": 0.0 if u == 0 else beta.ppf(0.025, u, NREP + 1 - u),
                            label + "_hi": 1.0 if u == NREP else beta.ppf(0.975, u + 1, NREP - u),
                        }
                    )
                out.append(r)
    return pd.DataFrame(out)


if __name__ == "__main__":
    verify_family()
    ans = simulate()
    ans.to_csv(OUT / "five-point.csv", index=False)
    print(
        ans[ans.case == "positive"].pivot(index="budget", columns="method", values="reject_count")
    )
    print("max overstated rate", ans.loc[ans.case != "invalid_pair", "over"].max())
