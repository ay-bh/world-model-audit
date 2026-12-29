"""Compare CartPole bounds from logs alone, comparison bits and exact products."""

from pole_data import *
from pole_audit import interval, ids_for, edges, base_log, lower, debit, SEEN
from pole_polytope import solve
from functools import lru_cache
import pandas as pd
from sparse import scores, endpoints
from itertools import product


def after(i):
    input_dir = where(i)
    source = np.load(input_dir / "logs.npz")
    qtab = np.load(input_dir / "models.npz")["q"]
    fit = np.load(input_dir / "fits.npz")
    x = source["x"][P:]
    obs = source["records"][P:].astype(np.int64)
    pa, pb = feedback(x)
    h, a, o, b = obs[:, :4].T
    t = pa[np.arange(N), h]
    d = np.where(a, t, 1.0 - t) * np.where(b, pb[o], 1.0 - pb[o])
    w = source["bits"]
    assert np.array_equal(w, d[:K] > edges()[:-1])
    prob = pd.read_csv(input_dir / "audit.csv")
    results = []
    for target, lbl in enumerate(["center", "survive"]):
        idx = ids_for(x, obs, target)
        cnt = np.bincount(idx, minlength=2048).reshape(64, 32)
        pilot = fit["p"][target]
        g = fit["g"]
        assert np.max(abs((pilot * g).sum(1) - 1)) < 1.0e-10
        for hist, kind in enumerate(["reduced", "history"]):
            q = qtab[target, hist]

            score = np.asarray([solve(z, r)[2] for z, r in zip(pilot * g, q)])
            assert np.min(score) > -1.00001
            width = max(1.0, -score.min() + 1.0e-9)
            L = max(0.0, lower(base_log(score, cnt, width), 0.01, width))
            event = pilot > q
            c = (q * event * g).sum(1)
            raw = event - c[:, None]
            guessed = g.ravel()[idx]
            hit = event.ravel()[idx]
            exact = hit[:K] * np.maximum(0.0, 1.0 - guessed[:K] / d[:K])
            full = max(0.0, lower(base_log(raw, cnt), 0.005) - debit(exact, 1.0, 0.005))

            ts = edges()
            x1, y1, b1 = scores(ts, w, guessed, hit, c[interval(x)], 0.05)
            sample = prob.loc[(prob.objective == lbl) & (prob.kind == kind) & (prob.k == K)]
            diffs = []
            for r in sample.itertuples():
                _, _, cmp = endpoints(x1, y1, b1 + 9.0e-10, r.risk)
                diffs.append(abs(cmp - r.lower))
            assert len(diffs) == 2 and max(diffs) < 1.2e-7
            result = sample.loc[sample.risk > 0.001].iloc[0]
            results.append(
                dict(
                    replicate=i - 1,
                    objective=lbl,
                    kind=kind,
                    ordinary=L,
                    full=full,
                    indexed=result.lower,
                    simple=result.simple,
                    earned=(score * cnt).sum() / N,
                    bit_check=max(diffs),
                )
            )
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    start = time.monotonic()
    with ProcessPoolExecutor(max_workers=cli.parse_args().jobs) as pool:
        table = pd.DataFrame([r for z in pool.map(after, range(2, REPS + 2)) for r in z])
    table.to_csv(OUT / "pole-controls.csv", index=False)
    print(table.groupby(["objective", "kind"]).mean().round(6).to_string())
    print("elapsed", time.monotonic() - start)
