"""Compare CartPole audits using known controller inputs or comparison bits."""

from pathlib import Path
import sys, csv
import numpy as np
import ordinary
from concurrent.futures import ProcessPoolExecutor

DIR = Path(__file__).resolve().parents[2] / "results/revision/ordinary"
archive = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(archive / "code/challenge"))
from pole_audit import P, N, K, rows, fit, edges, ids_for
from decision_audit import options, score
from pole_mechanics import first, last, outcomes, feedback, VEL, THETA

ALPHA = 0.05 / 3
ALL = 0.05 / (11 * 25 * 2)


def generate(i):
    rng = np.random.default_rng(np.random.SeedSequence([2026122082, i]))
    x = rng.uniform(-THETA, THETA, N)
    w = VEL[rng.integers(len(VEL), size=N)]
    h = (w > 0.0).astype(int)
    t, u = feedback(x)
    pa = t[np.arange(N), h]
    a = rng.random(N) < pa
    t0, v0 = first(x, w, a, 4)
    o = (t0 >= 0.0).astype(int)
    pb = u[o]
    b = rng.random(N) < pb
    live, angle, _ = last(t0, v0, b, 8)
    y = outcomes(live, angle, "center")
    log = np.column_stack([h, a, o, b, y]).astype(np.int8)
    product = np.where(a, pa, 1.0 - pa) * np.where(b, pb, 1.0 - pb)
    return x, log, (product[:K] > edges()[:-1])


def binary(x, r, bits, p, q, g, rho):
    from pole_audit import base_log, lower, debit

    event = p > q
    F = options(p, q, g)[-1]
    idx = ids_for(x, r, 0)
    count = np.bincount(idx, minlength=64 * 32).reshape(64, 32)
    t = edges()
    ans = {}
    for tag, val, price, span, cap in [
        ("tv_bit", event, (event * q * g).sum(1), 1.0, 1.0),
        ("decision_bit", F, np.full(64, 2.0), 2.0, 5.0),
    ]:
        pay = val * g / t[np.searchsorted(t, g)] - price[:, None]
        base = lower(base_log(pay, count, span), rho / 2, span)
        d = g.ravel()[idx[:K]]
        w = val.ravel()[idx[:K]]
        flag = bits & (d <= t[:-1])
        corr = K * w[flag] * d[flag] * (1 / t[:-1][flag] - 1 / t[1:][flag])
        bnd = cap * (K * np.max((1.0 - t[:-1] / t[1:])[t[:-1] >= 0.05]) + 1.0e-9)
        debitvec = np.zeros(K)
        debitvec[flag] = corr
        ans[tag] = max(0.0, base - debit(debitvec, bnd, rho / 2))
        if rho == ALPHA:
            orig = score(
                val,
                price,
                g,
                idx,
                bits,
                count,
                "kind",
                "trajectory" if tag == "tv_bit" else "decision",
                span,
                cap,
            )[0]["lower"]
            assert abs(ans[tag] - orig) < 1.0e-12
    return ans


def evaluate(i):
    primary = archive / "results/challenge/decisions/primary"
    log = np.load(primary / "logs.npz")
    model = np.load(primary / "models.npz")["q"]
    xp, rp = log["x"][:P], log["records"][:P]
    p = rows(xp, rp, 0, True)
    g = fit(xp, rp)
    if i == 0:
        x, r, bits = log["x"][P:], log["records"][P:], log["bits"]
    else:
        x, r, bits = generate(i)
    result, detail = [], []
    for kind, q in zip(("reduced", "history"), model):
        for alpha in (ALPHA, ALL):
            a, d = ordinary.compare(x, r, p, q, alpha)
            b = binary(x, r, bits, p, q, g, alpha)
            keys = dict(
                run=i, model=kind, level="individual" if alpha == ALPHA else "joint", risk=alpha
            )
            result.append({**keys, **a, **b})
            detail.extend({**keys, **item} for item in d)
    return result, detail


def write(name, batches):
    with (DIR / name).open("w", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(batches[0][0]))
        table.writeheader()
        for batch in batches:
            table.writerows(batch)


if __name__ == "__main__":
    DIR.mkdir(exist_ok=True, parents=True)
    import pandas as pd

    first_run = evaluate(0)
    print(pd.DataFrame(first_run[0]).T.to_string(), flush=True)
    assert abs(first_run[0][0]["decision_bit"] - 0.07230188591340658) < 1.0e-11
    with ProcessPoolExecutor(max_workers=3) as pool:
        allruns = [first_run, *pool.map(evaluate, range(1, 25))]
    write("bounds.csv", [p[0] for p in allruns])
    write("details.csv", [p[1] for p in allruns])
    table = pd.read_csv(DIR / "bounds.csv")
    for (model, level), df in table[table.run > 0].groupby(["model", "level"]):
        print(model, level)
        vals = df[
            [
                "tv_bit",
                "tv_known_inputs",
                "decision_bit",
                "decision_report",
                *[f"L{x}" for x in ordinary.SLOPES],
            ]
        ]
        print(
            pd.DataFrame(
                {
                    "min": vals.min(),
                    "mean": vals.mean(),
                    "max": vals.max(),
                    "above_5pts": (vals > 0.05).sum(),
                }
            ).to_string(),
            flush=True,
        )
