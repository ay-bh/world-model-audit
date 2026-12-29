"""Estimate decision loss, trajectory error and the limit C for each CartPole refit."""

from decision_data import *
from pole_audit import interval
from pole_polytope import solve
from pole_reference import margin
import pandas as pd


def representatives():
    x = np.random.default_rng(np.random.SeedSequence([SEED, 0])).uniform(-0.06, 0.06, NR)
    p = conditional(x, 8, "center", "direction")
    # Each probability is a count divided by 13, one trial per initial velocity.
    rows = np.c_[interval(x), np.rint(p.reshape(NR, 32) * 13)].astype(np.int16)
    _, j, rev = np.unique(rows, axis=0, return_index=True, return_inverse=True)
    assert np.array_equal(p, p[j[rev]]) and np.array_equal(feedback(x)[0], feedback(x[j[rev]])[0])
    assert np.array_equal(interval(x), interval(x[j[rev]]))
    np.savez(BASE / "profiles.npz", x=x[j], p=p[j], rev=rev)


def solve_one(i):
    ref = np.load(BASE / "profiles.npz")
    x, p, rev = ref["x"], ref["p"], ref["rev"]
    mu = feedback_weights(x)
    real = (mu * p).reshape(len(x), 32)
    init = bits(feedback(x)[0])[:, :, :, None]
    records = []
    for h, kind in enumerate(("reduced", "history")):
        q = np.load(at(i) / "models.npz")["q"][h, interval(x)]
        v = q.reshape(p.shape)
        sim = (v * mu).reshape(len(x), 32)
        tv = (abs(real - sim).sum(1) / 2)[rev]
        b = np.asarray([solve(a, c)[:2] for a, c in zip(real, q)])
        low, up = b[rev].T
        assert np.max(up - tv) < 1.0e-6 and np.min(low) > -1.0e-7
        chosen = v[..., 1].argmax(4)
        actual = p[..., 1]
        best = actual.max(-1)
        value = np.take_along_axis(actual, chosen[..., None], axis=-1)[..., 0]
        regret = ((best - value) * init).sum((1, 2, 3))[rev]
        predicted = sim[:, 1::2].sum(1)[rev]
        success = real[:, 1::2].sum(1)[rev]
        info = dict(replicate=i, kind=kind, n=NR, distinct=len(x))
        for key, arr in (
            ("V", tv),
            ("C", low),
            ("split", up),
            ("bias", success - predicted),
            ("loss", regret),
            ("prediction", predicted),
            ("success", success),
        ):
            info[key] = arr.mean()
            info[key + "_se"] = arr.std(ddof=1) / np.sqrt(NR)
        info["Cupper"] = up.mean() + margin(up, 0.05 / 3)
        info["Cjoint"] = up.mean() + margin(up, 0.05 / 144)
        records.append(info)
    return records


def report(df):
    init = pd.read_csv(OUT / "decision-scores.csv")
    ix = ["replicate", "kind", "risk"]
    key = ["replicate", "kind"]
    a = init.loc[init.target == "decision", ix + ["lower", "simple"]].rename(
        columns={"lower": "decision", "simple": "simple_decision"}
    )
    b = init.loc[init.target == "trajectory", ix + ["lower", "simple"]].rename(
        columns={"lower": "trajectory", "simple": "simple_trajectory"}
    )
    stats = a.merge(b, on=ix, validate="one_to_one").merge(df, on=key, validate="many_to_one")
    assert len(stats) == 96
    stats["reference"] = np.where(stats.risk > 0.001, stats.Cupper, stats.Cjoint)
    stats["margin"] = stats.trajectory - stats.reference
    stats["separation"] = (stats.margin > 0).astype(int)
    stats["positive"] = (stats.decision > 0).astype(int)
    stats["five"] = (stats.decision > 0.05).astype(int)
    stats["both"] = (stats.separation & stats.five).astype(int)
    stats["simple_both"] = (
        (stats.simple_trajectory > stats.reference) & (stats.simple_decision > 0.05)
    ).astype(int)
    stats.to_csv(OUT / "decision-comparison.csv", index=False)
    print(
        stats.query("replicate==1")[
            ["kind", "risk", "V", "C", "reference", "trajectory", "decision", "loss", "both"]
        ].to_string(index=False)
    )
    summary = []
    for (label, risk), g in stats.groupby(["kind", "risk"]):
        assert len(g) == GROUPS
        row = {"kind": label, "risk": risk}
        for col in [
            "V",
            "C",
            "bias",
            "loss",
            "reference",
            "trajectory",
            "decision",
            "simple_decision",
            "simple_trajectory",
        ]:
            row[col] = g[col].mean()
            row[col + "_sd"] = g[col].std(ddof=1)
        for col in ["separation", "positive", "five", "both", "simple_both"]:
            row[col] = int(g[col].sum())
        summary.append(row)
    f = pd.DataFrame(summary)
    f.to_csv(OUT / "decision-power.csv", index=False)
    print(
        f[
            [
                "kind",
                "risk",
                "V",
                "C",
                "loss",
                "bias",
                "trajectory",
                "decision",
                "separation",
                "positive",
                "five",
                "both",
                "simple_both",
            ]
        ].to_string(index=False)
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    representatives()
    with ProcessPoolExecutor(max_workers=cli.parse_args().jobs) as pool:
        result = pd.DataFrame(
            [d for batch in pool.map(solve_one, range(1, GROUPS + 1)) for d in batch]
        )
    result.to_csv(OUT / "decision-reference.csv", index=False)
    report(result)
