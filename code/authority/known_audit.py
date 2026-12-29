"""Test pilot-selected payoffs on held-out episodes for a known model."""

import numpy as np
import pandas as pd
from concurrent.futures import ProcessPoolExecutor
from audit import mixture_lower
from history_tree import frequencies, empirical, behavior, hierarchy, histories, joint, tv, K, J
from segments import TASKS, OUT, read
from prices import best_payoff


def one(task):
    x, ep, w = read(task, "test")
    _, _, idx = histories(x)
    p, mu, a = empirical(x, w)
    P = joint(p, mu)
    assert np.max(abs(P - np.bincount(idx, weights=w, minlength=K**J))) < 1.0e-9
    pilot, _, weight = read(task, "pilot")
    pp, mb, ap = empirical(pilot, weight)
    pa, pb = frequencies(pilot, weight * len(weight))
    designs = {
        "depth4": (hierarchy(pa, pb, 4), behavior(pa, 4)),
        "depth2": (hierarchy(pa, pb, 2), behavior(pa, 2)),
        "empirical": (pp, mb),
    }
    models = np.load(OUT / f"{task}-models.npz")
    reference = OUT / f"{task}-oracle-lp.csv"
    if not reference.exists():
        reference = next(OUT.glob(f"{task}-oracle-*.csv"))
    oracle = pd.read_csv(reference).set_index("model")
    rows = []
    for name, q in zip(models["name"], models["q"]):
        true = tv(P, joint(q, mu))

        # Use the test data to check the LP. Fit the scored payoffs on the pilot.
        f0, price0, check = best_payoff(p, q, mu)
        assert abs(true - oracle.loc[name, "tv"]) < 1.0e-8
        assert abs(check - oracle.loc[name, "R"]) < 1.0e-7
        assert abs(check - (P @ f0 - price0)) < 1.0e-7
        for key, (r, b) in designs.items():
            f, price, gain = best_payoff(r, q, b)
            assert abs(joint(r, b) @ f - price - gain) < 1.0e-7
            g = np.bincount(ep, weights=f[idx]) / np.bincount(ep)
            assert g.min() >= 0.0 and g.max() <= 1.0
            raw = g.mean() - price
            lower = max(0.0, mixture_lower(g, 0.05) - price)
            lower_joint = max(0.0, mixture_lower(g, 0.05 / (9 * 16 * 3)) - price)
            assert abs(P @ f - price - raw) < 1.0e-8 and raw <= check + 1.0e-7
            rows.append(
                dict(
                    task=task,
                    model=name,
                    design=key,
                    n=len(g),
                    windows=len(w),
                    archive_V=true,
                    archive_R=check,
                    price=price,
                    pilot_gain=gain,
                    observed_gain=raw,
                    sdev=g.std(ddof=1),
                    episode_lower=lower,
                    simultaneous=lower_joint,
                    diagnostic_fraction=lower / true,
                    passing=int(lower >= true / 2),
                )
            )
    return rows


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=4) as pool:
        data = [row for task in pool.map(one, TASKS) for row in task]
    d = pd.DataFrame(data)
    d.to_csv(OUT / "direct-held-out.csv", index=False)
    print(d.query('model=="lag4" and design=="depth4"').round(4).to_string(index=False))
    print(d.groupby(["model", "design"]).passing.sum().unstack())
