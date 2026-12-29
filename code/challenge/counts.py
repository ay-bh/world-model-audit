"""Compute required runs and inspections for the eight-path example."""

from pathlib import Path
import numpy as np, pandas as pd
from scipy.special import betaincinv
from scipy.stats import binom

OUT = Path(__file__).resolve().parents[2] / "results" / "challenge"
OUT.mkdir(exist_ok=True, parents=True)
ALPHA = 0.05
POWER = 0.80
TRUE = 7 / 8
COST = 3 / 8
V = TRUE - COST


def required(gap, tol):
    p = 1 - (V - tol) / gap
    if p <= 0:
        return 0
    return int(np.ceil(np.log(POWER / ALPHA) / (-np.log(p))))


def losses(k, method):
    zero = -np.expm1(np.log(ALPHA / 2) / k)
    if method == "fixed":
        return 0.5 * zero
    if method == "uniform":
        return (2 * k / (k + 2)) * (zero / 0.9999)
    raise KeyError(method)


def cutoff(n, candidate):
    if candidate >= 1:
        return n + 1
    m = int(binom.isf(ALPHA / 2, n, candidate)) + 1
    assert binom.sf(m - 1, n, candidate) <= ALPHA / 2 + 1.0e-12
    assert binom.sf(m - 2, n, candidate) > ALPHA / 2 - 1.0e-12
    return m


def run():
    records = []
    for n in (2048, 8192, 32768, 65536, 262144):
        c = int(binom.ppf(1.0 - POWER, n, TRUE))
        while binom.sf(c, n, TRUE) >= POWER:
            c += 1
        while binom.sf(c - 1, n, TRUE) < POWER:
            c -= 1
        assert binom.sf(c, n, TRUE) < POWER <= binom.sf(c - 1, n, TRUE)
        b = betaincinv(c, n - c + 1, ALPHA / 2) - COST
        for tol in (0.46, 0.49, 0.495, 0.499):
            needgen = required(V - 0.4, tol)
            needrec = required(V - 19 / 44, tol)
            for kind in ("uniform", "fixed"):
                stride = 2 if kind == "uniform" else 1
                size = np.arange(stride, n + 1, stride)
                delta = losses(size, kind)
                possible = np.flatnonzero(b - delta > tol)
                k = int(size[possible[0]]) if len(possible) else n
                m = cutoff(n, tol + COST + losses(float(k), kind))
                p = binom.sf(m - 1, n, TRUE)
                prior = (
                    0.0
                    if k <= stride
                    else binom.sf(
                        cutoff(n, tol + COST + losses(float(k - stride), kind)) - 1, n, TRUE
                    )
                )
                assert (p >= POWER) == bool(len(possible)) and prior < POWER
                if len(possible):
                    assert k >= max(needgen, needrec)
                records.append(
                    dict(
                        n=n,
                        tolerance=tol,
                        method=kind,
                        needed_generated=needgen,
                        needed_recorded=needrec,
                        attains=int(len(possible) > 0),
                        tested_k=k,
                        critical_success=m,
                        power=p,
                        power_previous=prior,
                    )
                )
    ans = pd.DataFrame(records)
    ans.to_csv(OUT / "check-counts.csv", index=False)
    print(
        ans.query("n in (8192,65536,262144) and tolerance in (.46,.49,.495)")
        .round(5)
        .to_string(index=False)
    )


if __name__ == "__main__":
    run()
