"""Compare decision bounds for CartPole refits across levels of controller access."""

from decision_data import *
from pole_audit import interval, ids_for, base_log, lower, debit
from decision_audit import options
from sparse import scores
import pandas as pd

RISK = 0.05 / 3


def known_support(p, q, g, minprob):
    s, d, t, _ = options(p, q, g)
    b = np.arange(2)[None, None, :, None]
    y = np.arange(2)[None, None, None, :]
    c = b == s[:, :, None, None]
    model = b == d[:, :, None, None]
    low = np.stack((c * y / (1 - minprob), 1 - c * (1 - y) / minprob))
    high = np.stack((model * y / minprob, 1 - model * (1 - y) / (1 - minprob)))
    weight = (p * g).reshape(NB, 8, 2, 2)
    a = (weight * low).sum((3, 4)).argmax(0)
    z = (weight * high).sum((3, 4)).argmin(0)
    L = np.where(a[:, :, None, None] == 0, low[0], low[1])
    U = np.where(z[:, :, None, None] == 0, high[0], high[1])
    use = ((L - U) * weight).sum((2, 3)) > 0.0
    keep = use & (s != d)
    return np.where(keep[:, :, None, None], L - U, 0.0).reshape(NB, 32)


NB = 64


def controls(i):
    path = at(i)
    record = np.load(path / "logs.npz")
    x, r, bit = record["x"][P:], record["records"][P:].astype(int), record["bits"]
    h, a, o, b, y = r.T
    cond = np.array([0.26, 0.5, 0.74])[(x >= 0).astype(int) + h]
    ub = np.where(o, 0.72, 0.28)
    final = np.where(b, ub, 1 - ub)
    actual = final * np.where(a, cond, 1.0 - cond)
    line = np.r_[np.linspace(0.0, 0.05, 257)[:-1], np.geomspace(0.05, 1.0, 3841)]
    assert np.array_equal(bit, actual[:K] > line[:-1])
    audits = pd.read_csv(path / "decision.csv")
    fits = np.load(path / "fits.npz")
    p, g = fits["p"], fits["g"]
    ids = ids_for(x, r, 0)
    bins = interval(x)
    count = np.bincount(ids, minlength=NB * 32).reshape(NB, 32)
    results = []
    for j, kind in enumerate(("reduced", "history")):
        q = np.load(path / "models.npz")["q"][j]
        s, d, _, F = options(p, q, g)

        flr = known_support(p, q, g, 0.25)
        floor_score = max(0.0, lower(base_log(flr, count, 4.0), RISK, 4.0))

        hist = 4 * h + 2 * a + o
        gain = ((b == s[bins, hist]).astype(float) - (b == d[bins, hist]).astype(float)) * y / final
        iw = base_log(gain, np.ones(N, dtype=int), 4.0)
        ipw = max(0.0, lower(iw, RISK, 4.0))

        factor = F.ravel()[ids]
        guess = g.ravel()[ids]
        bnd = lower(base_log(F - 2.0, count, 2.0), RISK / 2, 2.0)
        cost = factor[:K] * np.maximum(0.0, 1.0 - guess[:K] / actual[:K])
        full = max(0.0, bnd - debit(cost, 5.0, RISK / 2))

        error = []
        for label in ["decision", "trajectory"]:
            if label == "decision":
                values = factor
                price = 2.0
                cap = 5.0
                span = 2.0
            else:
                values = (p > q).ravel()[ids]
                price = ((p > q) * g * q).sum(1)[bins]
                cap = 1.0
                span = 1.0
            base, z, b0 = scores(line, bit, guess, values / cap, price / cap, 0.05)
            base *= cap
            z *= cap
            bmax = cap * (b0 + 9.0e-10)
            for row in audits.loc[(audits.kind == kind) & (audits.target == label)].itertuples():
                r0 = row.risk / 2
                lb = lower(base_log(base, np.ones(N), span), r0, span)
                pen = debit(z, bmax, r0)
                error.append(
                    max(
                        abs(lb - row.base_lower),
                        abs(pen - row.penalty),
                        abs(max(0.0, lb - pen) - row.lower),
                    )
                )
        assert max(error) < 1.0e-9
        primary = audits.query("kind==@kind and target=='decision' and risk>.001").iloc[0]
        results.append(
            dict(
                replicate=i,
                kind=kind,
                indexed=primary.lower,
                known_floor=floor_score,
                final_known=ipw,
                full=full,
                score_error=max(error),
            )
        )
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    with ProcessPoolExecutor(max_workers=cli.parse_args().jobs) as pool:
        table = pd.DataFrame(
            [v for batch in pool.map(controls, range(1, GROUPS + 1)) for v in batch]
        )
    table.to_csv(OUT / "decision-controls.csv", index=False)
    print(table.head(2).to_string(index=False))
    print(table.groupby("kind").mean().to_string())
