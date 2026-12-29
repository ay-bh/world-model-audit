"""Check the sharp bounds on hidden trajectory error with finite examples."""

from itertools import product
from fractions import Fraction as F
from functools import cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

rng = np.random.default_rng(20261222)


def proof_examples(n):
    a, b = F(n - 1, 2 * n), F(n + 1, 2 * n)
    mu = F(1, n)
    pi = [a, b]
    real = [F(1), F(2, n + 1)]
    pred = [F(1, 2), F(1)]

    target = np.array(
        [mu * pi[j] * (real[j] if y else 1 - real[j]) for j, y in product(range(2), repeat=2)]
    )
    qb = np.array(
        [mu * pi[j] * (pred[j] if y else 1 - pred[j]) for j, y in product(range(2), repeat=2)]
    )
    vv = n * sum(abs(target - qb)) / 2

    mix = mu * np.array([F(0), F(0), b * (1 - real[1]), b * real[1]]) + (n - 1) * mu * np.array(
        [F(0), mu / 2, F(0), F(0)]
    )
    assert np.array_equal(target, mix)

    cc = (
        abs(b * (1 - real[1])) + abs(b * real[1] - mu) + (n - 1) * (abs(mu / 2 - mu / 2) + mu / 2)
    ) / 2
    assert cc == n * target[2] == a
    assert vv - cc == F(n - 1, 4 * n)
    return vv, cc


@cache
def skeleton(m, k, l):
    strategies = list(product(range(k), repeat=m))
    n = len(strategies) * m * l
    tup = np.array(
        [
            (s, i, y, strategies[s][i])
            for s, i, y in product(range(len(strategies)), range(m), range(l))
        ]
    )
    s, i, y, a = tup.T
    idx = (i * k + a) * l + y
    e = coo_matrix((np.ones(n), (idx, np.arange(n))), shape=(m * k * l, 2 * n)).tocsr()

    seq = np.arange(n)
    ii = np.r_[seq, seq, seq + n, np.repeat(seq + n, m * l)]
    jj = np.r_[seq, seq + n, seq + n, np.repeat(s, m * l) * m * l + np.tile(np.arange(m * l), n)]
    const = np.r_[-np.ones(n), np.ones(2 * n)]
    return n, idx, e, ii, jj, const


def evaluate(z, q):
    m, k, l = z.shape
    n, idx, e, ii, jj, const = skeleton(m, k, l)
    vv = 0
    rep = z.sum(axis=(1, 2))
    pi = np.divide(z.sum(axis=2), rep[:, None], out=np.full((m, k), 1 / k), where=rep[:, None] > 0)
    vv = np.abs(z - q * pi[:, :, None]).sum() / 2
    vals = np.r_[const, -np.repeat(q.ravel()[idx], m * l)]
    ub = coo_matrix((vals, (ii, jj)), shape=(2 * n, 2 * n)).tocsr()
    r = linprog(
        np.r_[np.zeros(n), -np.ones(n)],
        A_eq=e,
        b_eq=z.ravel(),
        A_ub=ub,
        b_ub=np.zeros(2 * n),
        bounds=(0, None),
        method="highs",
        options={"dual_feasibility_tolerance": 1e-9, "primal_feasibility_tolerance": 1e-9},
    )
    assert r.success, r.message

    # Repair roundoff on both sides so the primal and dual values bracket the optimum.
    a = np.maximum(r.x[:n], 0.0)
    totals = np.bincount(idx, weights=a, minlength=z.size)
    freq = np.bincount(idx, minlength=z.size)
    wts = np.divide(a, totals[idx], out=1.0 / freq[idx], where=totals[idx] > 0)
    a = wts * z.ravel()[idx]
    pp = a.reshape(-1, m, l).sum(2)
    weights = pp.sum(axis=1)
    cc = 0.5 * abs(a - np.repeat(weights, m * l) * q.ravel()[idx]).sum()

    b = np.clip(-r.ineqlin.marginals[n:], 0.0, 1.0)
    avg = (b * q.ravel()[idx]).reshape(-1, m * l).sum(1)
    prices = np.full(z.size, -np.inf)
    np.maximum.at(prices, idx, 1.0 - b + np.repeat(avg, m * l))
    dual = 1.0 - prices @ z.ravel()
    assert dual <= cc + 1e-9 and cc - dual <= 1e-6, (dual, cc, 1 + r.fun, r.x.min(), rep)

    lam = pp.sum(1)
    ratio = np.divide(pp, lam[:, None], out=np.zeros_like(pp), where=lam[:, None] > 0)
    h = (
        pp
        * np.maximum(
            0, 1 - np.divide(ratio, rep[None, :], out=np.zeros_like(pp), where=rep[None, :] > 0)
        )
    ).sum()
    upper = 1 - (z * q).sum()
    assert -1e-7 <= cc <= vv + 1e-7 <= upper + 2e-7

    bound = (m - 1) / (4 * m) - np.dot(rep - 1 / m, rep - 1 / m) / 8
    assert vv - dual <= bound + 1.1e-6
    assert vv - cc <= h + 1e-7 and h <= bound + 1e-7, (vv, cc, h, m)
    return vv, cc, h, upper


def explicit(m):
    z = np.zeros((m, 2, 2))
    q = np.zeros_like(z)
    z[:, 0, 1] = (m - 1) / (2 * m * m)
    z[:, 1, 1] = 1 / m**2
    z[:, 1, 0] = (m - 1) / (2 * m * m)
    q[:, 0, :] = 0.5 / m
    q[:, 1, 1] = 1 / m
    return z, q


def random_test(m, k, l, count):
    maxgap = -1
    for i in range(count):
        u = [0.3, 1, 3][i % 3]
        p = rng.dirichlet(np.ones(m) * u)
        s = rng.dirichlet(np.ones(m) * u)
        pi = rng.dirichlet(np.ones(k) * u, m)
        if i % 17 == 0:
            pi[0] = 0.0
            pi[0, -1] = 1.0
        if i % 19 == 0:
            p[0] = 0.0
            p /= p.sum()
        a = rng.dirichlet(np.ones(l) * u, (m, k))
        b = rng.dirichlet(np.ones(l) * u, (m, k))
        if i % 31 == 0:
            p = np.eye(m)[rng.integers(0, m)]
            a = np.eye(l)[rng.integers(0, l, (m, k))]
        v, c, h, top = evaluate(p[:, None, None] * pi[:, :, None] * a, s[:, None, None] * b)
        if i % 31 == 0:
            assert abs(v - top) < 1e-8 and abs(v - c) < 1e-7
        maxgap = max(maxgap, v - c)
    print(
        "LP checks including the nonuniform correction (reports,actions,outcomes,count)",
        m,
        k,
        l,
        count,
        "largest observed gap",
        maxgap,
        "uniform cap",
        (m - 1) / (4 * m),
    )


def universal():
    rng2 = np.random.default_rng(1031)
    for i in range(2000):
        p = q = d = b = np.ones(1)

        def grow(x, y):
            return np.repeat(x, 2) * np.stack([y, 1 - y], axis=1).ravel()

        for j in range(9):
            one = np.ones_like(p)
            v = rng2.beta(0.25, 0.25, len(p))
            w = rng2.beta(0.25, 0.25, len(p))
            if i % 4 == 0:
                w = w.round()
            if i % 7 == 0:
                v = v.round()
            if j % 2 == 0:
                p, q, d, b = grow(p, v), grow(q, w), np.repeat(d, 2), np.repeat(b, 2)
            else:
                p, q, d, b = np.repeat(p, 2), np.repeat(q, 2), grow(d, v), grow(b, w)
        assert abs((b * p).sum() - 1) < 1e-10
        v = 1.0 - (d * np.minimum(p, q)).sum()
        r = 1.0 - np.minimum(d * p, b * q).sum()
        assert v - r <= 0.25 + 1e-10 and v <= 1.0 - (p * d * q).sum() + 1e-10
    print("4-decision paths: 2000 comparisons passed")


if __name__ == "__main__":
    for m in range(2, 1025):
        proof_examples(m)
    print("Exact arithmetic on the family m=2,...,1024 passed.")
    for m in range(2, 8):
        v, c = proof_examples(m)
        a, b, h, t = evaluate(*explicit(m))
        assert abs(float(v) - a) < 1e-8 and abs(float(c) - b) < 1e-8
        print("Equality by LP for m, V, C, gap", m, v, c, v - c)
    for args in [
        (2, 2, 2, 600),
        (2, 3, 3, 200),
        (3, 2, 2, 200),
        (3, 3, 2, 100),
        (4, 2, 2, 100),
        (5, 2, 2, 50),
    ]:
        random_test(*args)
    universal()
