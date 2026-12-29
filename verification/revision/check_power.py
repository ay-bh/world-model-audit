"""Verify inspection counts and check the score identity on irregular grids."""

from math import log, expm1, ceil
import numpy as np
from scipy.stats import binom, beta
from fractions import Fraction


def largest(n):
    m = int(binom.ppf(0.2, n, 0.875))
    assert binom.sf(m - 1, n, 0.875) >= 0.8 and binom.sf(m, n, 0.875) < 0.8
    return m


def correction(k, fixed):
    return (0.5 if fixed else 2 * k / (k + 2) / 0.9999) * (-expm1(log(0.025) / k))


def enough(n, t, fixed):
    k = np.arange(1 if fixed else 2, n + 1, 1 if fixed else 2)
    ell = beta.ppf(0.025, largest(n), n - largest(n) + 1)
    costs = (0.5 if fixed else 2 * k / (k + 2) / 0.9999) * (-np.expm1(log(0.025) / k))
    works = np.flatnonzero(ell > t + 3 / 8 + costs)
    if len(works) == 0:
        return None
    j = int(k[works[0]])

    def power(k):
        if k <= 0:
            return 0.0
        z = t + 3 / 8 + correction(k, fixed)
        if z >= 1:
            return 0.0
        a = int(binom.isf(0.025, n, z)) + 1
        return binom.sf(a - 1, n, 0.875)

    assert power(j) >= 0.80 and power(j - (1 if fixed else 2)) < 0.80
    return j


expect = {
    (8192, 0.46): [6, 4, 61, 248],
    (8192, 0.49): [27, 18, None, None],
    (65536, 0.46): [6, 4, 49, 200],
    (65536, 0.49): [27, 18, 289, 1158],
}
for (n, t), r in expect.items():
    m = [ceil(log(16) / log((0.5 - b) / (t - b))) for b in (0.40, float(Fraction(19, 44)))]
    m.extend(enough(n, t, b) for b in [True, False])
    print(n, t, "necessary generated / recorded, sufficient fixed / grid", m)
    assert m == r

tested = 0
for k in (1, 2, 3, 4, 7, 12):
    grid = [Fraction(i**2, k**2) for i in range(k + 1)]
    up = lambda x: next(v for v in grid if v >= x)
    points = grid + [(u + v) / 2 for u, v in zip(grid[:-1], grid[1:])]
    for G in points:
        for D in points:
            init = G / up(G) if G else 0
            total = sum(G * (1 / l - 1 / r) for l, r in zip(grid[1:-1], grid[2:]) if 0 < G <= l < D)
            assert init - total == (G / max(up(G), up(D)) if G else 0)
            tested += 1
print("Exact rational path identities on irregular grids, including endpoints", tested)
