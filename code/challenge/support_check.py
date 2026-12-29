"""Check the support boundary and fixed logging rules on finite examples."""

from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from csv import writer

ROOT = Path(__file__).resolve().parents[2] / "results" / "challenge"


def paths(mu, o, pi, y):
    return mu[:, None, None, None] * o[:, :, None, None] * pi[:, :, :, None] * y


def tv(p, q):
    return np.maximum(p - q, 0.0).sum()


def support_lp(p, w, reference, recorded):
    n = p.size
    allowed = p.ravel() > 0
    H = np.eye(n)
    if recorded:
        for h in range(len(reference)):
            ii = slice(h * 8, h * 8 + 8)
            H[ii, ii] -= w[h].ravel()[:, None]
        rhs = np.zeros(n)
    else:
        rhs = w.ravel()
    A = [np.ones(n)]
    b = [1.0]
    for x in range(len(reference)):
        for o in range(2):
            row = np.zeros_like(p)
            row[x, o, :, :] = -reference[x, o, 1]
            row[x, o, 1, :] += 1.0
            A.append(row.ravel())
            b.append(0.0)
    A = np.asarray(A)
    bounds = [(0.0, 1.0 if hit else 0.0) for hit in allowed] + [(0.0, 1.0)] * n
    sol = linprog(
        np.r_[np.zeros(n), np.ones(n)],
        A_ub=np.c_[H, -np.eye(n)],
        b_ub=rhs,
        A_eq=np.c_[A, np.zeros_like(A)],
        b_eq=b,
        bounds=bounds,
        method="highs",
        options={"primal_feasibility_tolerance": 1.0e-10, "dual_feasibility_tolerance": 1.0e-10},
    )
    assert sol.success and np.max(abs(A @ sol.x[:n] - b)) < 1.0e-8
    return sol.fun


def conditional(r, shape):
    x = r.beta(0.5, 0.5, size=shape)
    x = np.where(r.random(size=shape) < 0.5, x, np.round(x))
    return np.stack([1.0 - x, x], -1)


def worlds(trials=550):
    r = np.random.default_rng(4211024)
    k = 4
    result = []
    for recorded in [False, True]:
        strict = ties = pos = 0
        smallest = np.inf
        for j in range(trials):
            p0 = r.dirichlet(np.ones(k))
            if j % 3 == 0:
                p0[-1] = 0.0
                p0 /= p0.sum()
            q0 = r.dirichlet(np.ones(k))
            a0 = r.dirichlet(np.ones(k))
            if j % 5 == 0:
                a0 = [0.0, 0.15, 0.05, 0.8]
                a0 = np.asarray(a0)
            op, oq, oa = [conditional(r, k) for _ in range(3)]
            g, h = conditional(r, (k, 2)), conditional(r, (k, 2))
            p_y, q_y, a_y = [conditional(r, (k, 2, 2)) for _ in range(3)]
            p = paths(p0, op, g, p_y)
            w = paths(np.ones(k) if recorded else q0, oq, g, q_y)
            H = support_lp(p, w, g, recorded)
            V = tv(p, paths(p0 if recorded else q0, oq, g, q_y))
            assert -1.0e-8 <= H <= V + 1.0e-8
            if H > 1.0e-8:
                pos += 1
            if V > H + 1.0e-8:
                strict += 1
            else:
                ties += 1
            current = paths(a0, oa, h, a_y)
            u = paths(a0 if recorded else q0, oq, h, q_y)
            survived = np.where(p > 0, np.minimum(current, paths(a0, oa, g, a_y)), 0.0)
            penalty = 1.0 - survived.sum()
            slack = tv(current, u) + penalty - H
            smallest = min(smallest, slack)
            assert slack >= -2.0e-8
        print(
            "recorded", recorded, "V>H", strict, "V=H", ties, "H>0", pos, "minimum slack", smallest
        )
        result.append((recorded, strict, ties, pos, smallest))
    return result


def boundary():
    p = np.zeros(8)
    p[1::2] = 0.25
    co = np.zeros(8)
    total = 0.0
    for a, b, r, w in ((0, 0, 0.5, 0.25), (0, 1, 1 / 3, 3 / 8), (1, 0, 2 / 3, 3 / 8)):
        x = np.zeros(8)
        x[2 * a + 1] = r
        x[4 + 2 * b + 1] = 1.0 - r
        y = np.zeros(8)
        for o, j in enumerate([a, b]):
            y[4 * o + 2 * j + 1] = 0.25 if j == 0 else 0.0
            y[4 * o + 2 * j] = 0.5 - y[4 * o + 2 * j + 1]
        co += w * x
        total += w * tv(x, y)
    assert np.allclose(p, co) and np.isclose(total, 11 / 16)
    g = np.ones((1, 2, 2)) * 0.5
    w = paths(np.ones(1), np.ones((1, 2)) * 0.5, g, np.array([[[[0.5, 0.5], [1.0, 0.0]]] * 2]))
    for rec in (False, True):
        assert np.isclose(support_lp(p.reshape(1, 2, 2, 2), w, g, rec), 0.75)
    print("Boundary witness V=H=3/4 and split cost 11/16 verified")


def columns(k):
    m = k // 2
    L = 1 << (int(np.ceil(np.log(k))) + 1).bit_length()
    assert m >= 6 * L and L >= np.ceil(np.log(k)) + 2 and L / 2 < np.ceil(np.log(k)) + 2

    indices = np.arange(int(np.floor(m * np.log(k))) + 1)
    i = np.arange(m)
    h = (indices[:, None] + i) // m
    assert h.max() < L
    parity = h % 2
    walsh = np.bitwise_count(h & (i % L)) % 2
    signs = (2.0 * np.column_stack([parity, walsh]) - 1.0).astype(np.float32)
    correct = 0
    smallest = 1.0
    for begin in range(0, len(indices), 256):
        a = indices[begin : begin + 256]
        disagree = (2 * m - signs[a] @ signs.T) / 2.0
        assert np.equal(disagree, disagree.round()).all()

        sep = abs(a[:, None] - indices)
        assert np.all(np.minimum(m, sep + 1) <= 4 * disagree + 1)
        far = disagree[sep >= m + 1]
        if len(far):
            smallest = min(smallest, far.min() / (2 * m))
        correct += sep.size
    print("k", k, "classes", len(indices), "ordered pairs", correct, "fraction far", smallest)
    return [k, m, L, len(indices), correct, float(smallest)]


if __name__ == "__main__":
    ROOT.mkdir(parents=True, exist_ok=True)
    boundary()
    with (ROOT / "support-check.csv").open("w", newline="") as f:
        w = writer(f)
        w.writerow(["recorded", "strict", "ties", "positive", "min_slack"])
        w.writerows(worlds())
    with (ROOT / "code-check.csv").open("w", newline="") as f:
        w = writer(f)
        w.writerow(["k", "m", "L", "classes", "pairs", "min_far_fraction"])
        for k in (128, 129, 256, 512, 1024):
            w.writerow(columns(k))
