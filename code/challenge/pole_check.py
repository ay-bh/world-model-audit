"""Replay CartPole trajectories and recheck the fixed-model audit scores."""

from pathlib import Path
import numpy as np
import pandas as pd
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import gymnasium as gym
import itertools, math
from concurrent.futures import ProcessPoolExecutor
import argparse

HOME = Path(__file__).resolve().parents[2] / "results" / "challenge"
PKG = HOME / "pole"
LEAVES = np.array(list(itertools.product((0, 1), repeat=5)))
H, A, O, B, Y = LEAVES.T
ST = np.array(list(itertools.product((0, 1), repeat=6)))
PERMIT = (A == ST[:, H]) & (B == ST[:, 2 + 2 * H + O])
K = 4096
N = 262144
NTRAIN = 65536


def overlap(real, model):
    j, i = np.nonzero(PERMIT.T)
    label = np.arange(len(j))
    total = 1024 + 64
    eq = np.zeros((96, total))
    eq[j, label] = 1.0
    eq[i + 32, label] = 1.0
    eq[np.arange(32, 96), 1024 + np.arange(64)] = -1.0
    rows = np.r_[label, label, 512 + label, 512 + label]
    cols = np.r_[label, 512 + label, 512 + label, 1024 + i]
    coef = np.r_[-np.ones(512), np.ones(1024), -model[j]]
    ub = csr_matrix((coef, (rows, cols)), shape=(1024, total))
    opt = linprog(
        np.r_[np.zeros(512), -np.ones(512), np.zeros(64)],
        A_eq=csr_matrix(eq),
        b_eq=np.r_[real, np.zeros(64)],
        A_ub=ub,
        b_ub=np.zeros(1024),
        bounds=(0.0, None),
        method="highs-ipm",
        options={
            "ipm_optimality_tolerance": 1.0e-10,
            "primal_feasibility_tolerance": 1.0e-9,
            "dual_feasibility_tolerance": 1.0e-9,
        },
    )
    if not opt.success:
        raise ArithmeticError(opt.message)
    v = opt.x[:512].clip(min=0.0)
    s = np.bincount(j, weights=v, minlength=32)[j]
    genuine = real[j] * np.divide(v, s, out=np.full(len(s), 1 / 16.0), where=s > 0)
    w = np.bincount(i, weights=genuine, minlength=64)
    assert np.max(abs(np.bincount(j, weights=genuine, minlength=32) - real)) < 1.0e-12
    same = np.minimum(genuine, model[j] * w[i]).sum()
    assert abs(opt.fun + same) < 5.0e-7
    return 1 - same


def table(x, m, target):
    z = np.zeros((len(x), 32), np.int16)
    for j in range(-6, 7):
        for a, b in itertools.product((0, 1), repeat=2):
            pos = x.copy()
            vel = np.full(len(x), j * 0.15)
            good = np.ones(len(x), bool)
            for step in range(4 + m):
                sign = 2 * (a if step < 4 else b) - 1
                w = (sign * 10 + np.sin(pos) * (0.05 * vel**2)) / 1.1
                accel = (19.6 * np.sin(pos) - 2 * np.cos(pos) * w) / (4 / 3 - np.cos(pos) ** 2 / 11)
                pos, vel = pos + vel / 50, vel + accel / 50
                good &= np.abs(pos) <= np.pi / 15.0
                if step == 3:
                    o = (pos >= 0).astype(int)
            y = (good & (abs(pos) < np.pi / 45.0)) if target == "center" else good
            z[np.arange(len(x)), 16 * int(j > 0) + 8 * a + 4 * o + 2 * b + y] += 1
    return z


def replay(x, env, m, center):
    z = np.zeros(32, int)
    for j in range(-6, 7):
        for a, b in itertools.product((0, 1), repeat=2):
            env.reset(seed=402)
            env.state = np.array([0.0, 0.0, x, 3.0 * j / 20])
            for u in range(4 + m):
                _, _, done, _, _ = env.step(a if u < 4 else b)
                if u == 3:
                    o = int(env.state[2] >= 0)
                if done:
                    break
            y = int(not done and (not center or abs(env.state[2]) < np.pi / 45.0))
            z[16 * int(j > 0) + 8 * a + 4 * o + 2 * b + y] += 1
    return z


def interval(x):
    return np.searchsorted(np.linspace(-0.06, 0.06, 65)[1:-1], x, side="right")


def eb(z, width):
    return (
        np.std(z, ddof=1) * math.sqrt(2 * math.log(200) / len(z))
        + width * 7 * math.log(200) / (3 * (len(z) - 1))
        + 1e-7
    )


def contrast(job):
    task, kind = job
    target, m = [("center", 8), ("survive", 6)][task]
    ix = np.random.default_rng(np.random.SeedSequence([275931064, 1])).uniform(-0.06, 0.06, 65536)
    hist = table(ix, m, target)
    grid = interval(ix)
    matrix = np.column_stack([grid, hist])
    _, sites, ids = np.unique(matrix, axis=0, return_index=True, return_inverse=True)
    cc = np.load(PKG / "primary" / "models.npz")["q"][task, kind]
    angle = ix[sites]
    results = []
    env = gym.make("CartPole-v1").unwrapped
    for j, x in enumerate(angle):
        idx = sites[j]
        if kind == 0:
            assert np.array_equal(hist[idx], replay(x, env, m, target == "center"))
        s = hist[idx] / 13.0
        q = cc[grid[idx]]
        a = 0.5 + 0.12 * np.sign(x) + 0.12 * (2 * H - 1)
        pa = np.where(A == 1, a, 1 - a)
        pi = pa * np.where(B == O, 0.72, 0.28)
        v = (pi * np.maximum(s - q, 0.0)).sum()
        c = overlap(pi * s, q)
        gain = 0.0
        actual = pi @ (s * Y)
        pred = pi @ (q * Y)
        for first in range(0, 32, 4):
            gains = s[first + 1 : first + 4 : 2]
            choice = q[first + 1 : first + 4 : 2].argmax()
            gain += pa[first] * (gains.max() - gains[choice])
        results.append((v, c, gain, actual, pred))
    env.close()
    arr = np.array(results)[ids]
    C = arr[:, 1]
    bias = arr[:, 3] - arr[:, 4]
    gap = arr[:, 2]
    ref = pd.read_csv(HOME / "pole-reference.csv")
    row = ref.loc[
        (ref.objective == target) & (ref.kind == ("history" if kind else "reduced"))
    ].iloc[0]
    primary = [
        row.V,
        row.C,
        row.loss,
        row.success,
        row.prediction,
        row.Cupper,
        row.bias_lo,
        row.bias_hi,
        row.loss_lo,
    ]
    got = [
        *arr.mean(0),
        C.mean() + eb(C, 1),
        bias.mean() - eb(bias, 2),
        bias.mean() + eb(bias, 2),
        gap.mean() - eb(gap, 1),
    ]
    err = abs(np.array(got) - primary)
    assert err.max() < 8.0e-7, err
    return dict(
        objective=target,
        kind=row.kind,
        n=len(ix),
        profiles=len(angle),
        rechecked=(1 - kind) * 52 * len(angle),
        max_gap=err.max(),
        upper=got[5],
        loss_lower=got[-1],
    )


def calc_score():
    src = PKG / "primary"
    files = np.load(src / "logs.npz")
    f = np.load(src / "fits.npz")
    x = files["x"][NTRAIN:]
    h, a, o, b, y, _ = files["records"][NTRAIN:].astype(int).T
    idx = interval(x)
    loc = 16 * h + 8 * a + 4 * o + 2 * b + y
    q = np.load(src / "models.npz")["q"][0, 0]
    payoff = np.greater(f["p"][0], q)
    g = f["g"]
    paid = np.einsum("xy,xy,xy->x", payoff, q, g)
    hit = payoff[idx, loc]
    proxy = g[idx, loc]
    t = np.array(
        [0.05 * i / 256 if i < 256 else 0.05 * 20 ** ((i - 256) / 3840) for i in range(K + 1)]
    )
    cost = np.zeros(K)
    for j in range(1, K):
        if hit[j] and t[j] >= proxy[j] and files["bits"][j]:
            cost[j] = K * proxy[j] * (t[j + 1] - t[j]) / (t[j] * t[j + 1])
    ordinary = hit * proxy / t[np.searchsorted(t, proxy)] - paid[idx]

    def solve_bets(values, stakes, upper, limit):
        lo, hi = 0.0, limit
        stake = np.asarray(stakes)
        stat = np.array([np.log(1.0 + w * values).sum() for w in stake])
        for _ in range(62):
            mid = (lo + hi) / 2.0
            reject = (stat - len(values) * np.log(1 + stake * mid)).max() >= np.log(
                len(stake) / 0.005
            )
            if reject == upper:
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2

    l = solve_bets(ordinary, [0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95], False, 1.0)
    cap = K * (1.0 - 20 ** (-1.0 / 3840)) + 1.0e-9
    u = solve_bets(cost, -np.array([0.1, 0.25, 0.5, 0.75, 0.95, 0.9999]) / cap, True, cap)
    low = l - u - 1.0e-7
    row = (
        pd.read_csv(src / "audit.csv")
        .query("objective=='center' and kind=='reduced' and k==4096 and risk>.001")
        .iloc[0]
    )
    assert abs(low - row.lower) < 1.0e-8
    print("Independent first lower endpoint", low)


if __name__ == "__main__":
    cmd = argparse.ArgumentParser()
    cmd.add_argument("--jobs", type=int, default=4)
    calc_score()
    with ProcessPoolExecutor(max_workers=cmd.parse_args().jobs) as pool:
        records = pd.DataFrame(pool.map(contrast, itertools.product((0, 1), repeat=2)))
    records.to_csv(HOME / "pole-check.csv", index=False)
    print(records.to_string(index=False))
