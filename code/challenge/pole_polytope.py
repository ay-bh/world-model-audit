"""Compute the recorded-start limit C for a two-decision tree."""

from itertools import product
from functools import lru_cache
from scipy.sparse import csr_matrix, eye, hstack
from scipy.optimize import linprog
import numpy as np


H, A, O, B, Y = np.indices([2] * 5).reshape(5, 32)
# A strategy specifies two first actions and four follow-ups, one per report pair.
T = np.array(list(product(range(2), repeat=6)))
OK = (T[:, H] == A) & (T[:, 2 + 2 * H + O] == B)
I, J = np.nonzero(OK)
assert OK.shape == (64, 32) and OK.sum() == 512 and np.all(OK.sum(1) == 8)
NC = len(I)
U = eye(NC, format="csr")
R = csr_matrix((np.ones(NC), (J, np.arange(NC))), shape=(32, NC))
EQ = hstack([R, csr_matrix((32, NC))], format="csr")
CO = np.r_[np.zeros(NC), np.ones(NC)]
SEL = csr_matrix((np.ones(NC), (I, np.arange(NC))), shape=(64, NC))
OPTIONS = {"primal_feasibility_tolerance": 1.0e-9, "dual_feasibility_tolerance": 1.0e-9}


def solve(z, q):
    W = q[None, :] * OK
    assert (
        abs(z.sum() - 1) < 1.0e-10
        and min(z) >= 0.0
        and min(q) >= 0.0
        and abs(W.sum(1) - 1.0).max() < 1.0e-10
    )
    H0 = U - (SEL[I, :].multiply(q[J, None]))
    res = linprog(
        CO,
        A_ub=hstack([H0, -U], format="csr"),
        b_ub=np.zeros(NC),
        A_eq=EQ,
        b_eq=z,
        bounds=(0.0, None),
        method="highs-ds",
        options=OPTIONS,
    )
    if not res.success:
        raise RuntimeError(res.message)
    g = res.eqlin.marginals.copy()
    m = np.where(OK, g, -np.inf).max(1)
    violation = (W * np.maximum(g[None, :], m[:, None] - 1)).sum(1).max()
    # Subtract the worst violation to keep the lower bound feasible despite roundoff.
    g -= max(violation, 0.0)
    assert np.min(g) >= -1.00001
    low = z @ g
    x = res.x[:NC].clip(min=0.0)
    den = (R @ x)[J]
    a = z[J] * np.divide(x, den, where=den > 0, out=np.full_like(x, 1.0 / 16))
    assert np.max(abs(R @ a - z)) < 1.0e-10
    high = np.abs(a - q[J] * (SEL @ a)[I]).sum() / 2.0
    assert -1.0e-8 < high - low < 1.0e-6 and abs(high - res.fun) < 1.0e-6
    return low, high, g


@lru_cache(maxsize=4096)
def cached(z, q):
    return solve(np.array(z), np.array(q))
