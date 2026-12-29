"""Compute reference errors and audit benchmarks on the robot archive."""

from pathlib import Path
import argparse
import tempfile
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from history_tree import J, A, H, K, R, tv, empirical, histories, joint
from backend import compile_solver, evaluate, save
from segments import read, TASKS, OUT


def projection(P, q, visits):
    # Only edges visited under the real law can contribute to the overlap.
    ha = np.flatnonzero(visits > 0)
    l = np.flatnonzero(P > 0)
    h = np.unique(ha // A)
    ne, nl, nh = len(ha), len(l), len(h)
    idx = np.full(R, -1, int)
    idx[ha] = np.arange(ne)

    def parent(nodes):
        r = (nodes - 1) // 2
        assert (idx[r] >= 0).all()
        return idx[r], np.where((nodes - 1) % 2, q[r], 1 - q[r])

    r, u = parent(h[1:])
    s, v = parent(H + l)
    rows = np.r_[
        np.searchsorted(h, ha // A),
        np.arange(1, nh),
        np.arange(nh, nh + nl),
        np.arange(nh, nh + nl),
    ]
    # The variables are ne edge flows followed by nl leaf overlaps.
    cols = np.r_[np.arange(ne), r, s, np.arange(ne, ne + nl)]
    M = coo_matrix(
        (np.r_[np.ones(ne), -u, -v, np.ones(nl)], (rows, cols)), shape=(nh + nl, ne + nl)
    ).tocsr()

    scale = 1.0e5
    ans = linprog(
        np.r_[np.zeros(ne), -np.ones(nl)],
        A_ub=M,
        b_ub=np.r_[scale, np.zeros(nh - 1 + nl)],
        bounds=np.c_[np.zeros(ne + nl), np.r_[np.full(ne, scale), P[l] * scale]],
        method="highs",
        options=dict(primal_feasibility_tolerance=1.0e-9, dual_feasibility_tolerance=1.0e-9),
    )
    if not ans.success:
        raise RuntimeError(ans.message)

    x = np.zeros(R)
    x[ha] = np.maximum(0, ans.x[:ne])
    x = x.reshape(-1, A)
    z = x.sum(1, keepdims=True)
    pi = np.divide(x, z, out=np.full_like(x, 1.0 / A), where=z > 0).ravel()
    distance = 1.0 + ans.fun / scale
    assert abs(tv(P, joint(q, pi)) - distance) < 2.0e-8
    return distance


def diagnostic(x, w, q, p, mu, a):
    h, y, l = histories(x)
    P = joint(p, mu)
    Q = joint(q, mu)
    assert np.max(abs(P - np.bincount(l, weights=w, minlength=K**J))) < 1.0e-10
    ce = lambda q: -np.sum(w[:, None] * np.log(np.where(y, q[h], 1.0 - q[h]))) / J
    brier = np.sum(w[:, None] * (q[h] - y) ** 2) / J
    tvs = [tv(P.reshape(K**t, -1).sum(1), Q.reshape(K**t, -1).sum(1)) for t in range(1, J + 1)]
    assert min(np.diff(tvs)) > -1.0e-9
    distance = tvs[-1]
    Rstar = projection(P, q, a)
    assert Rstar >= -2.0e-8 and Rstar <= distance + 2.0e-8
    assert abs(J * (ce(q) - ce(p)) - np.sum(P[P > 0] * np.log(P[P > 0] / Q[P > 0]))) < 1.0e-8
    return dict(
        tv=distance,
        R=Rstar,
        ce=ce(q),
        entropy=ce(p),
        brier=brier,
        one=np.sum(a * np.abs(p - q)) / J,
        tv1=tvs[0],
        tv3=tvs[2],
        leaf=np.sum(P > 0),
        actions=np.sum(a > 0),
        hist=np.sum(a.reshape(-1, A).sum(1) > 0),
    )


def analyze(task, run, grid, refit, limit=None):
    tape, ep, w = read(task, "test")
    p, mu, a = empirical(tape, w)
    active = np.asarray(a.reshape(-1, A).sum(1) > 0, dtype=np.int32)
    models = np.load(OUT / f"{task}-{'refit' if refit else 'models'}.npz")
    for tag, q in list(zip(models["name"], models["q"]))[:limit]:
        rec = dict(
            task=task,
            model=tag,
            grid=grid,
            n=len(tape),
            episodes=len(set(ep)),
            n_eff=1.0 / (w @ w),
            **diagnostic(tape, w, q, p, mu, a),
        )
        levels = [
            (-1, 0, "Dinf"),
            (-1, 2, "known"),
            (-1, 1, "reply"),
            (1, 0, "D1"),
            (1, 1, "C1"),
            (4, 0, "D4"),
            (4, 1, "C4"),
            (4, 2, "K4"),
            (16, 0, "D16"),
        ]
        for m, s, name in levels:
            price, gain, pwr, median = evaluate(run, p, q, mu, m, s, grid, active=active)
            rec.update({name: gain, "w" + name: price, "size10" + name: pwr})
        for sequence in [
            ("D1", "D4", "D16", "Dinf", "R", "tv"),
            ("D4", "C4", "K4", "known", "tv"),
            ("D1", "C1", "C4", "reply", "known"),
            ("Dinf", "reply"),
        ]:
            assert min(np.diff([rec[k] for k in sequence])) > -1.0e-7, (rec, sequence)
        assert -1.0e-7 < rec["R"] - rec["Dinf"] <= J / grid + 1.0e-6
        assert -1.0e-7 < rec["tv"] - rec["known"] <= 2 * J / grid + 1.0e-6
        print(
            task,
            tag,
            *[round(rec[k], 5) for k in ("tv", "R", "D1", "D4", "C4", "K4", "D16", "ce")],
            flush=True,
        )
        yield rec


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("task", choices=list(TASKS))
    cli.add_argument("--grid", type=int, default=2048)
    cli.add_argument("--limit", type=int)
    cli.add_argument("--refit", action="store_true")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run = compile_solver(tmp)
        ext = "-refit" if args.refit else ""
        if args.limit:
            ext += "-debug"
        save(
            analyze(args.task, run, args.grid, args.refit, args.limit),
            OUT / f"{args.task}-oracle{ext}-{args.grid}.csv",
        )
