"""Build the FetchPush inspection budget tables and figure."""

from paper_results import D, emit, rows, pct, INK, BLUE, ORANGE, GRID
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

LABELS = ["Linear", "Interaction"]
RULES = ["linear", "interaction", "neural"]
BUDGETS = [256, 512, 1024, 2048, 4096]


def frame(name):
    return pd.read_csv(D / (name + ".csv"))


def shift(h):
    return "Nominal" if h == 0 else "$" + str(h) + "$ cm"


def line(fields):
    return " & ".join(fields)


def make():
    r = frame("budget-reference").set_index(["policy", "shift_cm"])
    full = frame("budget-scores")
    assert len(r) == 6 and len(full) == 180 and len(full.query("risk<.01")) == 90
    columns = ["policy", "shift_cm", "rule", "k"]
    c = full[full.risk > 0.01].set_index(columns)
    d = full[full.risk < 0.01].set_index(columns).sort_index()
    main = []
    ab = []
    allrows = []
    for j, name in enumerate(LABELS):
        for cm in (0, -3, -4):
            ref = r.loc[(j, cm)]
            f = [name, shift(cm)] + [pct(ref[t]) for t in ["V", "C", "joint"]]
            for u in RULES:
                v = d.loc[(j, cm, u, 4096)]
                a = pct(v.lower)
                f.append(r"\textbf{" + a + "}" if v.difference > 0 else a)
                row = [name, shift(cm), u.title()]
                for k in BUDGETS:
                    row.append(pct(c.loc[(j, cm, u, k), "lower"]))
                row.append(pct(ref.upper))
                allrows.append(line(row))
            main.append(line(f))
            strip = [name, shift(cm)]
            for key in [
                "R",
                "C",
                "Csplit",
                "V",
                "upper",
                "joint",
                "predicted",
                "actual",
                "regret",
                "regret_se",
            ]:
                strip.append(pct(ref[key], 3 if key == "regret_se" else 2))
            ab.append(line(strip))
    rows("budgetmain", main)
    rows("budgetall", allrows)
    rows("budgetref", ab)
    table = []
    loss = frame("score-loss").set_index(columns)
    rates = frame("rate-check").query("risk>.01").set_index(columns)
    lb = []
    ctrl = []
    controls = frame("budget-controls").query("risk>.01").set_index(columns + ["log"])
    for j, lab in enumerate(LABELS):
        for cm in [0, -4]:
            for u in RULES:
                k = (j, cm, u, 4096)
                x = loss.loc[k]
                z = c.loc[k]
                assert abs(x.lower - z.lower) < 1.0e-8
                row = [lab, shift(cm), u.title()]
                for nm in ["V", "event", "action", "rounding", "score", "lower", "residual"]:
                    row.append(pct(x[nm], 3))
                table.append(line(row))
                w = rates.loc[k]
                rhs = [lab, shift(cm), u.title()] + [
                    pct(w[t], 3) for t in ["jensen", "original", "hybrid", "simple"]
                ]
                lb.append(line(rhs))
                if cm == -4:
                    kr = [lab, u.title(), pct(z.lower)]
                    kr.extend(pct(controls.loc[(*k, l), "lower"]) for l in ("full", *RULES))
                    ctrl.append(line(kr))
    rows("budgetloss", table)
    rows("budgetrate", lb)
    rows("budgetctrl", ctrl)
    curve(d)


def curve(ds):
    fig, axes = plt.subplots(1, 2, figsize=(6.43, 2.28), sharey=True)
    fig.subplots_adjust(left=0.093, bottom=0.253, right=0.98, top=0.75, wspace=0.12)
    colors = [BLUE, ORANGE, INK]
    values = []
    for j, ax in enumerate(axes):
        x = np.arange(5)
        v = ds.loc[(j, -4), :]
        ax.set_title(
            ["Original controller", "Controller with interaction"][j],
            fontsize=9.5,
            loc="left",
            pad=5,
            color=INK,
        )
        for u, col, m, ls in zip(RULES, colors, ["o", "s", "^"], ["-", "--", ":"]):
            y = 100 * np.array([v.loc[(u, k), "difference"] for k in BUDGETS])
            ax.plot(
                x,
                y,
                ls,
                marker=m,
                ms=4,
                lw=1.45,
                color=col,
                mew=0.6,
                mec="white",
                label=u.title() + " fit",
                zorder=4,
            )
            values += list(y)
        ax.axhline(0.0, color=INK, lw=1.1, zorder=3)
        ax.grid(axis="y", color=GRID, lw=0.62)
        ax.set_xticks(x, [f"{k:,}" for k in BUDGETS], fontsize=8.4)
        ax.tick_params(axis="y", labelsize=8.5, pad=2)
        ax.set_xlim(-0.18, 4.18)
    a = min(values)
    axes[0].set_ylim(min(-1.0, a - 0.55), max(2.0, max(values) + 0.7))
    axes[0].set_ylabel("Margin (points)", fontsize=8.8, labelpad=2.4)
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(
        handles,
        labels,
        fontsize=8.6,
        loc="upper center",
        bbox_to_anchor=(0.52, 1.015),
        frameon=False,
        ncol=3,
        handlelength=1.9,
        handletextpad=0.35,
        columnspacing=1.6,
    )
    fig.text(0.53, 0.042, "Runs with one additional bit", ha="center", fontsize=9, color=INK)
    emit(fig, "budget")


if __name__ == "__main__":
    make()
