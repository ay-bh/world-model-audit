"""Build CartPole tables and plot results by inspection budget and probability floor."""

from paper_results import D, emit, rows, pct, INK, BLUE, ORANGE, GRID
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt


def df(name):
    return pd.read_csv(D / (name + ".csv"))


def fmt(r, fields, n=2):
    return [pct(getattr(r, t), n) for t in fields.split()]


def line(fields):
    return " & ".join(fields)


def first():
    results = df("decision-comparison")
    s = results.query("risk>.001 and replicate==1")
    rows(
        "lead",
        [
            line(
                [r.kind.title()] + fmt(r, "prediction success V loss reference trajectory decision")
            )
            for r in s.itertuples()
        ],
    )
    lines = []
    for z in df("decision-power").itertuples():
        lines.append(
            line(
                [z.kind.title(), "Three" if z.risk > 0.001 else "All"]
                + fmt(z, "V C loss trajectory decision simple_decision")
                + list(map(str, (z.separation, z.positive, z.five, z.both)))
            )
        )
    rows("decisionpower", lines)
    lines = []
    for r in df("decision-controls").groupby("kind").mean().reset_index().itertuples():
        lines.append(line([r.kind.title()] + fmt(r, "known_floor indexed full final_known", 3)))
    rows("decisioncomparators", lines)
    z = df("pole-power")
    lines = []
    for r in df("pole-reference").itertuples():
        lines.append(
            line(
                [r.objective.title(), r.kind.title()]
                + fmt(r, "prediction success greedy best loss V C Cupper Cjoint", 2)
            )
        )
    rows("poleref", lines)
    cols = ["first", "average", "sd", "simple"]
    lines = []
    for r in z.loc[z.k == 4096].itertuples():
        lines.append(
            line(
                [r.objective.title(), r.kind.title(), "Single" if r.risk > 0.001 else "All"]
                + fmt(r, " ".join(cols))
                + [str(r.pass_count), str(r.simple_count)]
            )
        )
    rows("polepower", lines)
    rows(
        "polefirst",
        [
            line([r.objective.title(), r.kind.title()] + fmt(r, "ordinary full indexed simple"))
            for r in df("pole-controls")
            .groupby(["objective", "kind"])
            .mean()
            .reset_index()
            .itertuples()
        ],
    )
    curves(z)


def curves(frame):
    fig, ax = plt.subplots(1, 2, figsize=(6.43, 2.07))
    fig.subplots_adjust(left=0.095, bottom=0.25, right=0.985, top=0.83, wspace=0.4)
    z = frame[(frame.objective == "center") & (frame.kind == "reduced")]
    xx = np.arange(5)
    for k, (risk, v) in enumerate(z.groupby("risk")):
        v = v.sort_values("k")
        ax[0].plot(
            xx,
            v.pass_count,
            linestyle=["-", "--"][k],
            marker=["o", "s"][k],
            lw=1.5,
            ms=5,
            mec="white",
            mew=0.45,
            color=[BLUE, INK][k],
            label=["Simultaneous", "Individual"][k],
        )
    ax[0].set_title("Fixed model, 24 audits", loc="left", fontsize=9.7)
    ax[0].set_xticks(xx, ["256", "512", "1,024", "2,048", "4,096"], fontsize=8)
    ax[0].set_yticks([0, 6, 12, 18, 24], [0, 6, 12, 18, 24], fontsize=8.4)
    ax[0].set_ylim(-1, 25.5)
    ax[0].set_xlabel("Runs with an extra bit", fontsize=8.7, labelpad=3)
    ax[0].set_ylabel("Audits above the limit", fontsize=8.6, labelpad=3)
    ax[0].legend(loc="upper left", frameon=False, fontsize=8.3, borderaxespad=0.0)
    curve = df("floor-grid")
    x = 100 * curve.eta
    ax[1].set_title("Ordinary logs with a known floor", loc="left", fontsize=9.4)
    ax[1].axhline(5.0, lw=1.0, ls="--", color=ORANGE)
    ax[1].fill_between(x, 100 * curve.lower, 100 * curve.upper, color=BLUE, alpha=0.36)
    ax[1].plot(x, 100 * curve["mean"], lw=1.6, color=BLUE)
    ax[1].axvspan(15.3, 16.2, color=ORANGE, alpha=0.22)
    ax[1].set_xticks(
        [0.1, 5, 10, 15, 20, 25, 28], ["0.1", "5", "10", "15", "20", "25", "28"], fontsize=8.3
    )
    ax[1].set_yticks([4, 6, 8, 10, 12], [4, 6, 8, 10, 12], fontsize=8.3)
    ax[1].set_ylim(3.7, 12.3)
    ax[1].set_xlim(0.1, 28.4)
    ax[1].set_xlabel("Promised action probability floor (%)", fontsize=8.7, labelpad=3)
    ax[1].set_ylabel("Loss limit (points)", fontsize=8.6, labelpad=3)
    ax[1].text(0.85, 9.1, "Five-point crossover\n15.3% to 16.2%", fontsize=8.3, color=INK)
    for a in ax:
        a.grid(axis="y", color=GRID, linewidth=0.65)
    emit(fig, "frontier")


if __name__ == "__main__":
    first()
