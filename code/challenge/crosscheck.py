"""Independently check the FetchPush bounds for the shifted success sensor."""

import itertools, sys, argparse
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import pandas as pd
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "restarts"))
from predict import transition

D = ROOT / "results" / "challenge"
BASE = D / "offset"
PATH = list(itertools.product(range(2), repeat=3))
STRAT = list(itertools.product(range(2), repeat=2))
IDX = [(t, j) for t, row in enumerate(STRAT) for j, (o, a, y) in enumerate(PATH) if row[o] == a]
J = np.array([j for t, j in IDX])
T = np.array([t for t, j in IDX])
CONS = np.eye(8)[J].T
PICK = np.eye(4)[T].T
SPLIT = np.zeros((8, 16))
SPLIT[J, np.arange(16)] = 1.0
N = 16384
M = 32768
NV = 131072
I = np.eye(16)
Z = np.zeros((8, 16))
COST = np.r_[np.zeros(16), -np.ones(16)]
A0 = np.block([-I, I])
EQ = np.hstack([CONS, Z])


def cs(costs, z):
    U = np.zeros((4, 8))
    U[T, J] = costs[J]
    assert np.allclose(U.sum(1), 1)
    a = np.vstack([A0, np.hstack([-costs[J, None] * PICK[T], I])])
    op = linprog(
        COST,
        A_ub=a,
        b_ub=np.zeros(32),
        A_eq=EQ,
        b_eq=z,
        bounds=(0, None),
        method="highs-ipm",
        options={
            "primal_feasibility_tolerance": 1.0e-9,
            "dual_feasibility_tolerance": 1.0e-9,
            "ipm_optimality_tolerance": 1.0e-10,
        },
    )
    if not op.success:
        raise ArithmeticError(op.message)
    x = np.maximum(0.0, op.x[:16])
    d = (SPLIT @ x)[J]
    w = np.divide(x, d, out=np.full_like(x, 0.5), where=d > 0) * z[J]
    assert np.max(abs(SPLIT @ w - z)) < 1.0e-12
    val = 0.5 * np.abs(w - costs[J] * (PICK @ w)[T]).sum()
    assert abs((1.0 + op.fun) - val) < 5.0e-8
    return val


def site(job):
    d, i = job
    sl = slice(i * 1024, (i + 1) * 1024)
    db = np.load(BASE / "data.npz")
    x = db["r"][sl]
    q = transition(x).reshape(-1, 8)
    vals = db["data"][sl]
    phat = np.array([0.74, 0.26]) + 0.2 * ((x[:, 2:3] - 0.095) / 0.02 - 1.0)
    z = np.empty_like(q)
    for j, (o, a, y) in enumerate(PATH):
        freq = np.sum((vals[:, :, a, 0] == o) & (vals[:, :, a, 1 + d] == y), axis=1) / 9.0
        z[:, j] = freq * (phat[:, o] if a else 1.0 - phat[:, o])
    assert abs(z.sum(1) - 1).max() < 1.0e-12
    ref = np.array([cs(u, v) for u, v in zip(q, z)])
    return d, i, ref


def held(d):
    db = np.load(BASE / "data.npz")
    x = db["x"][M:]
    observed = db["obs"][M:, 0, d]
    prob = db["prop"][M:]
    lp = np.load(BASE / f"pilot-{d}.npz")
    p = lp["p"][N:]
    gamma = lp["gamma"][N:]
    q = lp["q"][N:]
    qd = transition(x)
    error = abs(qd - q).max()
    assert error < 2.0e-6, error
    f = p > q
    out = np.empty(NV)
    bound = np.empty(NV)
    rows = np.arange(NV)

    den = q[:, :, 0, :].sum(-1)
    qy = q / den[:, :, None, None]
    cost = (f * qy).sum(-1)
    budgets = (1 - gamma) * cost[:, :, 0] + gamma * cost[:, :, 1]
    prices = (budgets * den).sum(1)
    diff = np.zeros(NV)
    for i, w in enumerate(observed):
        o, a, y = PATH[w]
        pi1 = prob[i] if a else 1 - prob[i]
        assert (
            abs(pi1 - ((0.74 if o == 0 else 0.26) + 0.2 * ((x[i, 2] - 0.095) / 0.02 - 1))) < 1.0e-12
        )
        budget = budgets[i, o]
        model = qy[i, o]
        order = sorted(range(4), key=lambda k: -p[i, o, k // 2, k % 2] / model[k // 2, k % 2])
        used = 0.0
        terms = np.zeros(4)
        for k in order:
            mass = model[k // 2, k % 2] * (pi1 if k // 2 else 1.0 - pi1)
            terms[k] = min(1.0, max(0.0, (budget - used) / mass)) if mass > 0 else 1.0
            used += terms[k] * mass
        diff[i] = abs(used - budget)
        out[i] = terms[2 * a + y] - prices[i]

        bound[i] = abs(qd[i] - q[i]).sum()
    assert diff.max() < 1.0e-10
    original = np.concatenate([np.load(BASE / f"value-{d}-{j}.npz")["np"] for j in range(8, 72)])
    assert abs(original - out).max() < 1.0e-8
    return out, dict(
        max_score_difference=abs(original - out).max(),
        max_budget_error=diff.max(),
        max_kernel_entry_delta=error,
        max_reprice_allowance=bound.max(),
    )


def evalue(vals, alpha, B):
    a, b = 0.0, 1.0
    grid = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95]) / B
    summed = np.array([np.log1p(vals * d).sum() for d in grid])
    for _ in range(56):
        mid = (a + b) / 2.0
        if np.max(summed - len(vals) * np.log1p(grid * mid)) >= np.log(len(grid) / alpha):
            a = mid
        else:
            b = mid
    return max(0.0, a - 1.0e-7)


def run(jobs):
    results = np.zeros((2, N))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for d, i, val in pool.map(site, itertools.product(range(2), range(16))):
            results[d, i * 1024 : (i + 1) * 1024] = val
            if i % 4 == 3:
                print("recomputed reference", d, i + 1, flush=True)
    summary = []
    for d in range(2):
        upper = results[d]
        raw = np.concatenate([np.load(BASE / f"reference-{d}-{j}.npz")["cu"] for j in range(8)])
        err = np.max(abs(raw - upper))
        assert err < 2.0e-6
        x, km = held(d)
        paired = np.concatenate(
            [np.load(BASE / f"value-{d}-{j}.npz")["pair"] for j in range(40, 72)]
        )
        floor = -np.load(BASE / f"value-{d}-40.npz")["floor"].item()
        assert floor > 0
        for tests in (2, 3, 18):
            a = 0.05 / tests
            delta = np.log(2 / a)
            U = (
                upper.mean()
                + np.sqrt(2 * np.var(upper, ddof=1) * delta / N)
                + 7 * delta / (3 * (N - 1))
                + 1.0e-7
            )
            HL = x.mean() - np.sqrt(2 * np.log(1 / a) / NV) - 1.0e-7
            HU = upper.mean() + np.sqrt(np.log(1 / a) / (2 * N)) + 1.0e-7
            el = evalue(x, a, 1.0)
            pl = evalue(paired, a, floor)
            row = dict(
                shift_cm=-4 * d,
                comparisons=tests,
                risk=a,
                C_est=upper.mean(),
                C_upper=U,
                L=el,
                pair=pl,
                diff=el - U,
                holdout_Hoeffding=HL,
                reference_Hoeffding=HU,
                direct_diff_Hoeffding=HL - HU,
                lp_maxdiff=err,
                **km,
            )
            if tests == 2:
                df = pd.read_csv(D / "offset-scores.csv")
                main = df.loc[(df.shift_cm == -4 * d) & (df.method == "np")].iloc[0]
                assert abs(main.lower - el) < 1.0e-10 and abs(main.C_upper - U) < 1.0e-6
                assert (el > U) == (main.clears == 1)
            summary.append(row)
    df = pd.DataFrame(summary)
    df.to_csv(D / "independent-check.csv", index=False)
    print(df.round(9).to_string(index=False))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    run(cli.parse_args().jobs)
