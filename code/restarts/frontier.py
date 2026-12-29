"""Compute the ordinary-log limits R and C by linear programming."""

import itertools
import numpy as np
from scipy.optimize import linprog

T = np.array(list(itertools.product((0, 1), repeat=2)))
O, A, Y = np.indices((2, 2, 2)).reshape(3, 8)
MASK = A[None, :] == T[:, O]
I, J = np.where(MASK)
SPLIT = np.eye(8)[J].T
STRAT = np.eye(4)[I].T
ID = np.eye(16)
TOL = 8e-7


def bit(p):
    return np.stack((1 - p, p), -1)


# law() omits action probabilities. joint() supplies them from the controller.
def law(o, y):
    return bit(o)[:, :, None, None] * bit(y)


def joint(k, pi):
    return (k * bit(pi)[..., None]).reshape(-1, 8)


def models(q):
    return np.reshape(q, 8) * MASK


def safe(g, w):
    mt = np.max(np.where(MASK, g, -np.inf), axis=1)
    return np.max(np.sum(w * np.maximum(g, mt[:, None] - 1), axis=1))


def solve(z, q, details=True):
    w = models(q)
    assert np.allclose(w.sum(1), 1) and abs(z.sum() - 1) < 1.0e-8 and np.min(z) > -1.0e-10

    # For R, price the payoff against the best of the four pure strategies.
    r = linprog(
        np.r_[-z, 1.0],
        A_ub=np.c_[w, -np.ones(4)],
        b_ub=np.zeros(4),
        bounds=(0.0, 1.0),
        method="highs-ds",
    )
    assert r.success, r.message
    f = r.x[:8]
    f = f - np.max(w @ f)
    rv = f @ z
    assert abs(rv + r.fun) < TOL

    # For C, split each path's mass among strategies consistent with its actions.
    diff = ID - w[I, J, None] * STRAT[I]
    c = linprog(
        np.r_[np.zeros(16), np.ones(16)],
        A_ub=np.c_[diff, -ID],
        b_ub=np.zeros(16),
        A_eq=np.c_[SPLIT, np.zeros((8, 16))],
        b_eq=z,
        bounds=(0.0, None),
        method="highs-ds",
    )
    assert c.success, c.message
    g = np.maximum(c.eqlin.marginals, -1)
    violation = safe(g, w)
    assert violation < TOL, (violation, z, q, g)
    g -= max(0.0, violation)
    cv = g @ z
    assert abs(cv - c.fun) < TOL and rv <= cv + TOL
    a = np.zeros((4, 8))
    a[I, J] = np.maximum(0, c.x[:16])
    assert np.max(abs(a.sum(0) - z)) < TOL
    assert abs(np.abs(a - a.sum(1, keepdims=True) * w).sum() / 2 - cv) < TOL
    return (rv, cv, f, g, a) if details else (rv, cv)


def verify(tests=64):
    rng = np.random.default_rng(8944)
    y = np.ones((1, 2, 2)) * 7 / 8
    pi = np.ones((1, 2)) * 0.5
    z = joint(law(np.array([0.5]), y), pi)[0]
    q = law(np.array([0.5]), np.array([[[0.625, 0.125], [0.625, 0.125]]]))[0]
    r, c, f, g, a = solve(z, q)
    assert abs(r - 0.4) < 1.0e-9 and abs(c - 19 / 44) < 1.0e-9
    print("exact example", r, c, np.round(g, 4))
    for i in range(tests):
        vals = rng.beta(0.4, 0.4, 12)
        if i % 2 == 0:
            vals[np.abs(vals - 0.5) > 0.28] = np.round(vals[np.abs(vals - 0.5) > 0.28])
        p = law(vals[0:1], vals[1:5].reshape(1, 2, 2))
        q = law(vals[5:6], vals[6:10].reshape(1, 2, 2))
        pi = vals[10:12][None, :]
        z = joint(p, pi)[0]
        v = np.abs(z - joint(q, pi)[0]).sum() / 2
        r, c, f, g, a = solve(z, q[0])
        assert -TOL <= r and r <= c + TOL and c <= v + TOL and c < 2 * r - r * r + TOL
        assert safe(g, models(q[0])) < 1.0e-9

        w = models(q[0])
        pr = linprog(
            -np.r_[np.zeros(4), np.ones(8)],
            A_ub=np.c_[-w.T, np.eye(8)],
            b_ub=np.zeros(8),
            A_eq=[np.r_[np.ones(4), np.zeros(8)]],
            b_eq=[1.0],
            bounds=[(0, None)] * 4 + [(0, t) for t in z],
        )
        assert pr.success and abs(1 + pr.fun - r) < TOL
    print("tests", tests, "ok")


if __name__ == "__main__":
    verify()
