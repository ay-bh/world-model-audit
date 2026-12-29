"""Estimate decision loss, trajectory error and C for the fixed CartPole models."""

from pole_data import *
from pole_polytope import solve
from pole_audit import interval
from scipy.stats import beta
import pandas as pd


def margin(x, r, width=1.0):
    b = np.log(2 / r)
    return np.sqrt(2 * x.var(ddof=1) * b / len(x)) + 7 * width * b / (3 * (len(x) - 1)) + 1.0e-7


def reference(job):
    t, hist = job
    x = rng(1).uniform(-0.06, 0.06, size=NR)
    objective = ["center", "survive"][t]
    p = conditional(x, [8, 6][t], objective, "direction")
    bi = interval(x)
    q0 = np.load(WORK / "models.npz")["q"][t, hist]
    q = q0[bi].reshape(p.shape)
    pa = feedback_weights(x)
    z = p * pa
    zq = q * pa
    assert np.max(abs(z.reshape(NR, -1).sum(1) - 1.0)) < 1.0e-12
    assert np.max(abs(zq.reshape(NR, -1).sum(1) - 1.0)) < 1.0e-12
    v = np.abs(z - zq).reshape(NR, 32).sum(1) / 2

    _, idx, rev = np.unique(
        np.column_stack([bi, np.rint(13 * p.reshape(NR, -1))]).astype(np.int16),
        axis=0,
        return_index=True,
        return_inverse=True,
    )
    assert np.array_equal(z, z[idx[rev]]) and np.array_equal(q, q[idx[rev]])
    values = np.asarray([solve(z[i].ravel(), q[i].ravel())[:2] for i in idx])
    low, high = values[rev].T
    assert np.max(high - v) < 2.0e-7 and np.min(low) > -1.0e-7
    pred = zq[..., 1].sum((1, 2, 3, 4))
    actual = z[..., 1].sum((1, 2, 3, 4))
    bias = actual - pred

    a, _ = feedback(x)
    w = bits(a)[:, :, :, None]
    value = p[..., 1]
    choice = q[..., 1].argmax(-1)
    observed = np.take_along_axis(value, choice[..., None], axis=-1)[..., 0]
    greedy = (observed * w).sum((1, 2, 3))
    best = (value.max(-1) * w).sum((1, 2, 3))
    loss = best - greedy
    assert np.max(loss) <= 1 + 1.0e-10 and np.min(loss) >= -1.0e-10
    out = dict(objective=objective, kind=["reduced", "history"][hist], n=NR, distinct=len(idx))
    for key, y in dict(
        V=v,
        C=low,
        split=high,
        prediction=pred,
        success=actual,
        bias=bias,
        greedy=greedy,
        best=best,
        loss=loss,
    ).items():
        out[key] = y.mean()
        out[key + "_se"] = y.std(ddof=1) / np.sqrt(NR)
    out.update(
        Cupper=high.mean() + margin(high, 0.01),
        Cjoint=high.mean() + margin(high, 0.05 / 484),
        bias_lo=bias.mean() - margin(bias, 0.01, 2),
        bias_hi=bias.mean() + margin(bias, 0.01, 2),
        loss_lo=loss.mean() - margin(loss, 0.01),
    )
    return out


def report(tab):
    table = pd.read_csv(OUT / "pole-scores.csv")
    assert len(table) == 2 * REPS * 2 * 2 * 5
    sub = table.merge(
        tab[["objective", "kind", "Cupper", "Cjoint"]],
        on=["objective", "kind"],
        validate="many_to_one",
    )
    sub["endpoint"] = np.where(sub.risk < 0.001, sub.Cjoint, sub.Cupper)
    sub["margin"] = sub.lower - sub.endpoint
    sub["pass"] = sub.margin > 0
    sub.to_csv(OUT / "pole-comparison.csv", index=False)
    primary = sub.query(
        "objective=='center' and kind=='reduced' and replicate==1 and k==4096 and risk>.001"
    ).iloc[0]
    stats = tab.iloc[0]
    assert stats.objective == "center" and stats.kind == "reduced"
    print(
        "Primary",
        primary.lower,
        primary.Cupper,
        primary.margin,
        "success interval",
        stats.bias_lo,
        stats.bias_hi,
        "loss lower",
        stats.loss_lo,
    )
    print(
        "Composite result",
        bool(
            primary.margin > 0
            and stats.bias_lo > -0.01
            and stats.bias_hi < 0.01
            and stats.loss_lo > 0.05
        ),
    )
    print(
        tab[
            [
                "objective",
                "kind",
                "distinct",
                "V",
                "C",
                "Cupper",
                "Cjoint",
                "prediction",
                "success",
                "loss",
            ]
        ]
        .round(6)
        .to_string(index=False)
    )
    rows = []
    for (a, h, k, r), t in sub.groupby(["objective", "kind", "k", "risk"]):
        u = int(t["pass"].sum())
        assert len(t) == REPS and set(t.replicate) == set(range(1, REPS + 1))
        ci = (
            0.0 if u == 0 else beta.ppf(0.025, u, REPS + 1 - u),
            1.0 if u == REPS else beta.ppf(0.975, u + 1, REPS - u),
        )
        rows.append(
            dict(
                objective=a,
                kind=h,
                k=k,
                risk=r,
                average=t.lower.mean(),
                sd=t.lower.std(ddof=1),
                first=t.loc[t.replicate == 1].lower.values[0],
                pass_count=u,
                fraction=u / REPS,
                lo=ci[0],
                hi=ci[1],
                simple=t.simple.mean(),
                simple_count=int((t.simple > t.endpoint).sum()),
            )
        )
    results = pd.DataFrame(rows)
    results.to_csv(OUT / "pole-power.csv", index=False)
    print(results.loc[results.k == 4096].round(6).to_string(index=False))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=2)
    with ProcessPoolExecutor(max_workers=cli.parse_args().jobs) as pool:
        table = pd.DataFrame(pool.map(reference, [(t, h) for t in range(2) for h in range(2)]))
    table.to_csv(OUT / "pole-reference.csv", index=False)
    report(table)
