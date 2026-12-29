"""Compute one-bit audit power for the smooth example with separated starts."""

from pathlib import Path
import sys
from scipy.stats import binom
import numpy as np

sys.path.insert(0, str(Path(sys.argv[1]) / "code/challenge"))
import pole_audit as au
from decision_audit import score

n, k = au.N, au.K
t = au.edges()
bits = 0.5 > t[:-1]
assert not np.any(bits & (0.5 <= t[:-1]))
idx = np.zeros(k, dtype=int)
G = np.full((1, 2), 0.5)


def evaluate(r):
    counts = np.array([[n - int(r), int(r)]])
    out = []
    for tag, values, cost, span, scale in [
        ("trajectory", [0.0, 1.0], 0.25, 1.0, 1.0),
        ("decision", [1.0, 3.0], 2.0, 2.0, 5.0),
    ]:
        got = score(
            np.array([values]), np.array([cost]), G, idx, bits, counts, "example", tag, span, scale
        )[0]
        assert got["positive"] == 0 and got["risk"] == 0.05 / 3
        out.append(got["lower"])
    return np.array(out)


def minimum_count(a, b):
    lo, hi = -1, n
    assert (evaluate(hi) > [a, b]).all()
    while lo + 1 < hi:
        r = (hi + lo) // 2
        if (evaluate(r) > [a, b]).all():
            hi = r
        else:
            lo = r
    assert (evaluate(hi) > [a, b]).all() and not (evaluate(lo) > [a, b]).all()
    return hi


for tv, d in [(0.275, 0.05), (0.29, 0.076)]:
    i = minimum_count(tv, d)
    print(
        "To beat",
        tv,
        d,
        "need f count >=",
        i,
        "probability",
        binom.sf(i - 1, n, 0.55),
        "log failure probability",
        binom.logcdf(i - 1, n, 0.55),
    )
r = int(binom.ppf(0.05, n, 0.55))
print("Count with tail probability at least .95", r, "P[X>=r]", binom.sf(r - 1, n, 0.55))
print("Jointly with probability >= .95 the two bounds attain at least", evaluate(r))
print("At median count", evaluate(binom.ppf(0.50, n, 0.55)))
assert binom.sf(r - 1, n, 0.55) >= 0.95
assert (evaluate(r) > [0.275, 0.05]).all()
