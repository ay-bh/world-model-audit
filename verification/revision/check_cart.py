"""Check CartPole decision bounds and sensitivity to the action probability floor."""

import os, math
from pathlib import Path
import numpy as np
import pandas as pd

C = Path(__file__).resolve().parents[2] / "results/challenge"
R = Path(__file__).resolve().parents[2] / "results/revision"

Q = np.load(C / "decisions/primary/models.npz", allow_pickle=False)["q"][0].reshape(
    64, 2, 2, 2, 2, 2
)
choice = Q[..., 1].argmax(-1)
assert np.all(choice == np.arange(2))

N = 1 << 20
X = np.random.default_rng(3806251371).uniform(-0.06, 0.06, N)
omega = np.arange(-6, 7, dtype=float) * 0.15


def evolve(a, v, cmd, steps):
    force = 10 if cmd else -10
    alive = True
    for step in range(steps):
        s = np.sin(a)
        c = np.cos(a)
        dv = 2 * (9.8 * s - c * (force + 0.05 * s * v * v) / 1.1) / (4 / 3 - c * c / 11.0)
        a, v = a + v / 50, v + dv / 50
        alive = alive & (abs(a) <= np.pi / 15)
    return a, v, alive


bins = np.zeros(8**3)
for xx in np.split(X, 64):
    for a in (0, 1):
        th4, om4, alive = evolve(xx[:, None], omega, a, 4)
        assert alive.all()
        o = th4 >= 0
        y = []
        for b in (0, 1):
            th12, om12, alive = evolve(th4, om4, b, 8)
            y.append(alive & (abs(th12) < np.pi / 45))
        win_d = np.where(o, y[1], y[0])
        win_s = np.where(o, y[0], y[1])
        for h in (0, 1):
            p1 = 0.5 + 0.12 * (2 * (xx >= 0) - 1) + 0.12 * (2 * h - 1)
            w = (p1 if a else 1 - p1) / (13 * N)
            for r in (0, 1):
                mask = ((omega > 0) == h) & (o == r)
                mult = mask.sum(1)
                ws = (mask & win_s).sum(1)
                wd = (mask & win_d).sum(1)
                bins += np.bincount(mult * 64 + ws * 8 + wd, weights=w * mult, minlength=512)
inds = np.nonzero(bins)[0]
m, ks, kd = np.unravel_index(inds, (8, 8, 8))
s = ks / m
d = kd / m
wt = bins[inds]
assert abs(wt.sum() - 1) < 1.0e-11
print("Enumerated", N, "fresh starts,", len(m), "positive-mass history types.")
print("Decision loss on the sensitivity sample in points", 100 * np.dot(wt, np.maximum(s - d, 0)))

a, c, b, e = 0.28 * s, 0.28 * (1 - s), 0.72 * (1 - d), 0.72 * d


def B(eta):
    lower = np.maximum(a / (1 - eta), 1 - c / eta)
    upper = np.minimum(e / eta, 1 - b / (1 - eta))
    return np.maximum(0, lower - upper)


# As eta falls to zero, the limit can be positive only if c or e vanishes.
lim = np.where(c == 0, 1.0, a) - np.where(e == 0, 0.0, 1.0 - b)
lim = np.maximum(0.0, lim)
print("Unrestricted class 0, one-sided limit in points", 100 * np.dot(lim, wt))
print("Contributions to the one-sided limit")
for name, z in (
    ("alternative always succeeds only", (c == 0) & (e > 0)),
    ("recommended always fails only", (c > 0) & (e == 0)),
    ("both", (c == 0) & (e == 0)),
    ("neither", (c > 0) & (e > 0)),
):
    print(name, 100 * np.dot(lim[z], wt[z]))
assert np.max(abs(lim - B(1e-12))) < 2e-12
grid = pd.read_csv(C / "floor-grid.csv")
v = [np.dot(B(t), wt) for t in grid.eta]
print("Maximum discrepancy across 280 grid means", abs(grid["mean"] - v).max())
assert abs(grid["mean"] - v).max() < 1e-11
for eta in (0.001, 0.153, 0.158, 0.162, 0.25, 0.28):
    print("floor", eta, "estimate (points)", 100 * np.dot(B(eta), wt))
print(
    "5-point crossover using reported confidence endpoints",
    grid[grid.upper <= 0.05].eta.max(),
    grid[grid.lower > 0.05].eta.min(),
)
assert grid[grid.upper <= 0.05].eta.max() == 0.153 and grid[grid.lower > 0.05].eta.min() == 0.162

p = pd.read_csv(C / "decision-controls.csv").query('kind=="reduced"').sort_values("replicate")
q = (
    pd.read_csv(R / "ordinary/bounds.csv")
    .query('run>0 and model=="reduced" and level=="individual"')
    .sort_values("run")
)
assert len(p) == len(q) == 24
vals = [p.indexed, p.full, p.known_floor, p.final_known, q.decision_bit, q.decision_report]
means = np.array([i.mean() * 100 for i in vals])
print("Mean lower bounds in points", means)
print(
    "Exact product wins",
    int((p.full > p.indexed).sum()),
    "Known inputs wins",
    int((q.decision_report > q.decision_bit).sum()),
)
assert np.all(means.round(2) == [7.06, 9.08, 7.80, 10.84, 6.77, 10.39])
p = pd.read_csv(C / "decision-scores.csv").query('kind=="reduced" and target=="decision"')
for rho, r in p.groupby("risk"):
    print(
        "Refits",
        rho,
        len(r),
        100 * r.lower.mean(),
        int((r.lower > 0.05).sum()),
        "Simpler method",
        100 * r.simple.mean(),
        int((r.simple > 0.05).sum()),
    )
print(
    "Calculated k thresholds, generated and recorded with tolerances .46 / .49",
    [
        [
            math.ceil(math.log(0.8 / 0.05) / math.log((0.50 - base) / (t - base)))
            for t in (0.46, 0.49)
        ]
        for base in (0.40, 19 / 44)
    ],
)
print(
    "At loss .1123 threshold .05, .8 power, .05 risk, minimum inspections",
    math.ceil(math.log(0.8 / 0.05) / math.log(0.1123 / 0.05)),
)
