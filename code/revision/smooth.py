"""Check the smooth example with separated start regions."""

from fractions import Fraction as F
from itertools import product
from math import comb, sqrt, log, expm1, exp
import numpy as np
from scipy.stats import binom

ONE = F(1)
HALF = F(1, 2)


def pm(t, k):
    return t if k else ONE - t


def make(c, hidden):
    real, model = {}, {}
    regret = F(0)
    for o, a, y in product(range(2), repeat=3):
        flip = a != o
        if hidden is None:
            report = HALF
            other = HALF
            success = (F(3, 4) if flip else F(13, 20)) + c
        else:
            common = o == hidden
            report = F(2, 3) if common else F(1, 3)
            other = F(3, 8) if common else F(3, 4)
            success = (F(3, 5) if common else F(9, 10)) + c
        shared = pm(other, flip)
        real[o, a, y] = report * shared * pm(success, y)
        model[o, a, y] = HALF * shared * pm(F(9, 20) if flip else F(19, 20), y)
        assert F(1, 4) <= shared <= F(3, 4)
        assert F(1, 20) <= success <= F(19, 20)
    assert sum(real.values()) == sum(model.values()) == 1
    for o in [0, 1]:

        def mean(a):
            return real[o, a, 1] / (real[o, a, 1] + real[o, a, 0])

        mu = sum(real[o, a, y] for a, y in product(range(2), repeat=2))
        regret += mu * max(F(0), mean(1 - o) - mean(o))
    tv = sum(abs(real[k] - model[k]) for k in real) / 2
    assert all(((a != o) == bool(y)) == (real[o, a, y] > model[o, a, y]) for o, a, y in real)
    pathmean = lambda law: sum(v for (o, a, y), v in law.items() if (a != o) == bool(y))
    assert pathmean(real) == F(11, 20)
    assert tv == pathmean(real) - pathmean(model)
    assert tv == (F(3, 10) if hidden is None else F(11, 40))
    assert regret == (F(1, 10) if hidden is None else 0)
    if hidden is None:
        assert sum(v for (o, a, y), v in real.items() if y) == F(7, 10) + c
        assert sum(v for (o, a, y), v in model.items() if y) == F(7, 10)
    return real


for c in [F(-1, 100), F(0), F(1, 100)]:
    target, left, right = [make(c, t) for t in (None, 0, 1)]
    assert all(target[k] == (left[k] + right[k]) / 2 for k in target)
print("Exact endpoints and midpoint. The three laws are affine in the offset.")
print("Target TV 3/10, loss 1/10. All alternatives TV 11/40, loss 0.")
print("One-record mixture agreement, command floor, signs, optimal event, and means verified.")
n = 2**18
k = 2**12
M = 2**48
alpha = beta = 0.05
collision = comb(n, 2) / M
log_nocoll = np.log1p(-np.arange(n) / M).sum()
assert -expm1(log_nocoll) <= collision
print("Collision union bound", collision, "actual", -expm1(log_nocoll))
print("Ordinary power at most", alpha + collision)

edges = np.arange(k + 1) / k
left, right = edges[:-1], edges[1:]
flag = HALF > left
assert not (flag & (left >= 0.5)).any()
u = left >= 0.5
coeff = k * 0.5 * (1 / left[u] - 1 / right[u])
assert max(coeff) < 2
print("Correction caps", coeff.max(), 3 * coeff.max())

p = np.linspace(0.0, 1.0, 2**14 + 1)
for j in range(0, len(p), 150):
    z = p[j : j + 150]
    got = 0.5 / (np.maximum(0.5, np.ceil(z * k) / k))
    telescope = 1.0 - ((z[:, None] > left[u]).astype(float) @ coeff) / k
    assert np.max(abs(got - telescope)) < 2e-13


mean_margin = sqrt(log(4 / alpha) / (2 * n))
sampling = sqrt(log(1 / beta) / (2 * n))
c_tv = -4 * expm1(log(alpha / 4) / k)
c_loss = -12 * expm1(log(alpha / 4) / k)
ltv = 0.30 - mean_margin - sampling - c_tv
ld = 0.10 - 2 * (mean_margin + sampling) - c_loss
print("Sampling, confidence and charge margins", sampling, mean_margin, c_tv, c_loss)
print("With probability >= .95 both lower bounds reach", ltv, ld)
assert ltv > 0.29 and ld > 0.076


def power(tv, loss):
    want = max(0.25 + tv + c_tv, (1 + loss + c_loss) / 2) + mean_margin

    return binom.sf(int(want * n), n, 0.55)


print("Probability of exceeding .290 TV and .076 loss", power(0.29, 0.076))
assert power(0.29, 0.076) > 0.95


for m in [4, 8, 12]:
    for r in [F(1, 4), F(2, 3)]:
        for z in range(1, m + 1):
            exact = sum(F(comb(m - z, t - z)) * r**t * (1 - r) ** (m - t) for t in range(z, m + 1))
            assert exact == r**z
            for t in range(m + 1):
                pr = sum(F(comb(m, j)) * r**j * (1 - r) ** (m - j) for j in range(t + 1, m + 1))
                if t > r * m:
                    assert float(pr) <= exp(-2 * m * (float(t / m - r)) ** 2)
print("Small-cell binomial retention and upper tails checked.")
