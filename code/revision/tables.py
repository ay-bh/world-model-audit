"""Build the controller access tables for CartPole and FetchReach."""

from pathlib import Path
import pandas as pd
import sys

ROOT = Path(__file__).resolve().parents[2]
Y = ROOT / "results/revision"
L = ROOT / "outputs/rows"


def rows(name, records):
    with (L / (name + ".tex")).open("w") as f:
        for row in records:
            print(" & ".join(row) + r" \\", file=f)


def pct(val):
    return f"{100 * val:.2f}"


def cart():
    f = pd.read_csv(Y / "ordinary/bounds.csv")
    z = f[(f.run > 0) & (f.model == "reduced")]
    a = z[z.level == "individual"]
    b = z[z.level == "joint"]
    assert len(a) == len(b) == 24
    for field, bit in [("decision_report", "decision_bit"), ("tv_known_inputs", "tv_bit")]:
        assert (a[field] > a[bit]).all()
    assert (b["decision_report"] > 0.05).sum() == 24 and (b["decision_bit"] > 0.05).sum() == 7
    c = f.query('model=="history"')
    assert (c[["decision_report", "decision_bit"]] == 0.0).all(axis=None)
    r = f[(f.run == 0) & (f.model == "reduced") & (f.level == "individual")].iloc[0]
    refits = (
        pd.read_csv(ROOT / "results/challenge/decision-controls.csv")
        .query('kind=="reduced"')
        .sort_values("replicate")
    )
    assert refits.replicate.tolist() == list(range(1, 25))
    assert (refits.full > refits.indexed).all() and (
        refits.known_floor > refits.indexed
    ).sum() == 23
    assert abs(refits.indexed.iloc[0] - r.decision_bit) < 1.0e-11

    def profile(name, values):
        assert len(values) == 24 and values.notna().all()
        return [name, pct(values.mean()), pct(values.min()) + "--" + pct(values.max())]

    rows(
        "cartaccess",
        [
            profile("4,096 comparisons", refits.indexed),
            [""] + profile("4,096 exact products", refits.full),
            [""] + profile(r"Both final probabilities at least $.25$", refits.known_floor),
            [""] + profile(r"All final probabilities and a $.25$ floor", refits.final_known),
        ],
    )
    rows(
        "cartinputs",
        [
            profile("4,096 comparisons", a.decision_bit),
            [""] + profile(r"Last push depends only on tilt direction", a.decision_report),
        ],
    )

    lines = []
    for field, title in [
        ("decision_report", "Loss, final input known"),
        ("decision_bit", "Loss, bits"),
        ("tv_known_inputs", "TV, inputs known"),
        ("tv_bit", "TV, bits"),
    ]:
        out = [title]
        for df in [a, b]:
            v = df[field]
            out.extend([pct(v.mean()), pct(v.min()) + "--" + pct(v.max()), str((v > 0.05).sum())])
        lines.append(out)
    rows("cartfixed", lines)
    slopes = ["0", "0.25", "1", "4", "16", "64", "256"]
    records = []
    for name, df in [("Original", None), ("New sets, mean", a), ("New sets, corrected mean", b)]:
        records.append(
            [name] + [pct(r["L" + s] if df is None else df["L" + s].mean()) for s in slopes]
        )
    rows("cartslope", records)


def reach():
    f = pd.concat([pd.read_csv(Y / ("reach_" + label + ".csv")) for label in ["blind", "controls"]])
    assert len(f) == 10
    labels = {
        "ordinary": "Ordinary log, maximum over all actions",
        "inputs": "Controller inputs known",
        "bits": "4,096 comparisons",
        "products": "4,096 exact products",
        "full": "Executable controller",
    }
    lines = []
    for method, label in labels.items():
        t = f[f.method == method].sort_values("risk", ascending=False)
        assert len(t) == 2
        assert (t.loss == 0).all()
        lines.append([label] + [pct(r.TV) for r in t.itertuples()])
    rows("reachaccess", lines)
    f = pd.read_csv(Y / "reach_reference.csv")
    records = []
    labs = {
        "TV": "Trajectory TV",
        "loss": "Loss from final choice",
        "predicted": "Predicted success, original controller",
        "observed": "Observed success, original controller",
        "following": "Success following the model",
        "best": "Success under the best last command",
    }
    for row in f[f.risk < 0.01].itertuples():
        records.append(
            [
                labs[row.item],
                pct(row.estimate),
                f"{100 * row.se:.3f}",
                pct(row.low) + "--" + pct(row.high),
            ]
        )
    rows("reachref", records)
    records = []
    for label in ["bit", "product"]:
        z = pd.read_csv(Y / ("reach_" + label + "_detail.csv"))
        for r in z[z.risk > 0.01].itertuples():
            records.append(
                [
                    label.title(),
                    r.target.capitalize() if r.target == "loss" else r.target,
                    pct(r.base),
                    pct(r.ordinary),
                    str(r.count),
                    pct(r.correction),
                    pct(r.correction_upper),
                    pct(r.bound),
                ]
            )
    rows("reachdetail", records)


if __name__ == "__main__":
    cart()
    if "--cart" not in sys.argv:
        reach()
