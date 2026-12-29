"""Verify the CartPole refit estimates of C using the dual linear program."""

from pathlib import Path
from itertools import product
import sys
from math import log
import numpy as np
import pandas as pd
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

h, a, o, b, y = np.array(list(product((0, 1), repeat=5))).T
strategy = np.array(list(product((0, 1), repeat=6)))
match = (strategy[:, h] == a) & (strategy[:, 2 + 2 * h + o] == b)
ti, j = np.nonzero(match)
m = len(j)
assert m == 512
r = np.arange(m)
row = np.r_[r, r, r + m, r + m, r + 2 * m, r + 2 * m, 3 * m + ti]
col = np.r_[j, 96 + r, j, 32 + ti, 32 + ti, 96 + r, 96 + r]
bound = np.r_[np.zeros(2 * m), np.ones(m), np.zeros(64)]
cost = np.tile(np.repeat([1.0, -1.0], m), 3)


def solve(z, q):
    mat = coo_matrix((np.r_[cost, q[j]], (row, col)), shape=(3 * m + 64, 96 + m)).tocsc()
    lp = linprog(
        np.r_[-z, np.zeros(64 + m)],
        A_ub=mat,
        b_ub=bound,
        bounds=(None, None),
        method="highs-ipm",
        options=dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9),
    )
    assert lp.success
    g = lp.x[:32]
    peak = np.where(match, g, -np.inf).max(axis=1)
    violation = (q * match * np.maximum(g, peak[:, None] - 1)).sum(axis=1).max()
    price = z @ (g - max(0.0, violation))

    # Use the dual multipliers to recover a feasible split and hence an upper bound.
    assign = -(lp.ineqlin.marginals[:m] + lp.ineqlin.marginals[m : 2 * m])
    assignment = np.zeros_like(match, dtype=float)
    assignment[ti, j] = np.maximum(0.0, assign)
    total = assignment.sum(axis=0)
    assignment[:, total == 0.0] = match[:, total == 0.0]
    assignment *= z / assignment.sum(axis=0)
    assert np.max(abs(assignment.sum(0) - z)) < 1e-10
    candidate = q * match * assignment.sum(axis=1)[:, None]
    upper = abs(assignment - candidate).sum() / 2
    assert abs(price - upper) < 1e-7 and abs(price + lp.fun) < 1e-7
    return price, upper


def selected_loss(frame):
    return frame[(frame.replicate == 1) & (frame.kind == "reduced")].loss.iloc[0]


def main(root):
    path = root / "results" / "challenge"
    base = path / "decisions"
    # Run cached first. It builds profiles.npz and the 24 fits used below.
    ref = np.load(base / "profiles.npz")
    x, kernel, ids = ref["x"], ref["p"], ref["rev"]
    bins = np.digitize(x, np.linspace(-0.06, 0.06, 65)[1:-1])
    first = 0.5 + 0.12 * np.sign(x[:, None]) + 0.12 * (2 * h - 1)
    second = 0.28 + 0.44 * o
    z = kernel.reshape(len(x), 32) * np.where(a, first, 1 - first) * np.where(b, second, 1 - second)
    assert abs(z.sum(axis=1) - 1.0).max() < 1e-11
    reports = pd.read_csv(path / "decision-comparison.csv")
    worst = np.zeros(3)
    hits = np.zeros((2, 2), int)
    n = len(ids)
    for rep in range(1, 25):
        model = np.load(base / ("primary" if rep == 1 else f"group-{rep}") / "models.npz")["q"]
        for typ, name in enumerate(("reduced", "history")):
            if rep == 1 and typ == 0:
                value = kernel[..., 1]
                policy = model[typ, bins].reshape(len(bins), 2, 2, 2, 2, 2)[..., 1].argmax(-1)
                prob = 0.5 + 0.12 * np.sign(x[:, None]) + 0.12 * np.array([-1.0, 1.0])
                weight = np.stack((1 - prob, prob), axis=2)[:, :, :, None]
                pick = np.take_along_axis(value, policy[..., None], axis=-1)[..., 0]
                greedy = (weight * pick).sum((1, 2, 3))[ids].mean()
                informed = (weight * value.max(-1)).sum((1, 2, 3))[ids].mean()
                print("Success under model and informed decisions", greedy, informed)
                assert abs(informed - greedy - selected_loss(reports)) < 1.0e-10
            rows = np.array([solve(zi, model[typ, bi]) for zi, bi in zip(z, bins)])
            high = rows[ids, 1]
            diff = np.abs(rows[:, 0] - rows[:, 1]).max()
            selected = reports[(reports.replicate == rep) & (reports.kind == name)]
            assert len(selected) == 2
            for s in selected.itertuples():
                t = log(2.0 / s.risk)
                upper = (
                    high.mean()
                    + np.sqrt(2 * t * high.var(ddof=1) / n)
                    + 7 * t / (3 * (n - 1))
                    + 1e-7
                )
                err = [diff, abs(s.C - rows[ids, 0].mean()), abs(upper - s.reference)]
                worst = np.maximum(worst, err)
                assert max(err) < 1.0e-7 and (s.trajectory > upper) == bool(s.separation)
                if s.risk < 0.001:
                    hits[typ, 0] += int(s.trajectory > upper)
                    hits[typ, 1] += int(s.trajectory > upper and s.decision > 0.05)
        if rep % 6 == 0:
            print("Verified refits", rep, flush=True)
    print("Signed-score LPs", 48 * len(x), "scene draws", n)
    print("Maximum absolute differences (duality, C, C upper)", worst)
    print("Simultaneous passes (trajectory, both), reduced and history", hits.tolist())
    assert hits.tolist() == [[24, 18], [0, 0]]


if __name__ == "__main__":
    main(Path(sys.argv[1]))
