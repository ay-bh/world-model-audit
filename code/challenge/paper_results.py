"""Plot robot calibration and build the robot, FetchPush and running-example tables."""

from pathlib import Path
import numpy as np, pandas as pd
import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib import font_manager

SANS = next(
    f
    for f in ["Arial", "Helvetica", "Liberation Sans", "DejaVu Sans"]
    if f in {x.name for x in font_manager.fontManager.ttflist}
)
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / "results" / "challenge"
S = ROOT / "outputs"
OUT = S / "fig"
ROWS = S / "rows"
OUT.mkdir(parents=True, exist_ok=True)
ROWS.mkdir(parents=True, exist_ok=True)
INK = "#000000"
SLATE = "#000000"
BLUE = "#1B6FB5"
ORANGE = "#D9743F"
GREY = "#62728a"
GRID = "#d4dfe4"
PALE = "#f3f7f8"
plt.rcParams.update(
    {
        "font.family": SANS,
        "font.size": 9,
        "pdf.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.spines.left": False,
        "axes.spines.bottom": False,
        "axes.facecolor": "white",
        "axes.labelcolor": INK,
        "text.color": INK,
        "xtick.color": SLATE,
        "ytick.color": SLATE,
        "xtick.major.size": 0,
        "ytick.major.size": 0,
        "axes.axisbelow": True,
    }
)


def emit(fig, name):
    fig.savefig(OUT / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def rows(name, lines):
    (ROWS / f"{name}.tex").write_text("".join(x + r" \\" + "\n" for x in lines))


LABELS = {
    "clean": "Wipe",
    "pour": "Pour",
    "plug": "Plug",
    "hang": "Hang",
    "scoop": "Scoop",
    "fold": "Fold",
    "line": "Line bin",
    "install": "Nozzle",
    "tissue": "Tissue",
}


def keyrow(ax, handles=None, labels=None, cols=2):
    kw = dict(
        loc="lower left",
        bbox_to_anchor=(-0.035, 1.018),
        frameon=False,
        fontsize=8.5,
        ncol=cols,
        handletextpad=0.3,
        handlelength=1.1,
        columnspacing=0.95,
        borderaxespad=0.0,
        borderpad=0.0,
    )
    if handles is not None:
        ax.legend(handles, labels, **kw)
    else:
        ax.legend(**kw)


def headings(ax, title, xmax, xlabel, step):
    ax.set_title(title, fontsize=9.4, color=INK, loc="left", pad=24)
    ax.grid(axis="x", color=GRID, linewidth=0.68)
    ax.set_xlim(-0.45, xmax + 0.45)
    ax.set_xticks(np.arange(0, xmax + 0.1, step))
    ax.set_xlabel(xlabel, fontsize=8.8, labelpad=3)
    ax.tick_params(axis="both", labelsize=8.45)


def robot():
    d = pd.read_csv(D / "sensitivity.csv").query("method=='tree' and depth==1 and block==1")
    m = d.pivot(index="task", columns="split", values="conditional").loc[list(LABELS)]
    power = pd.read_csv(D / "power-summary.csv").query("mode=='clustered'").set_index("setting")
    fig, (ax, bx) = plt.subplots(
        1, 2, figsize=(6.42, 2.47), gridspec_kw={"width_ratios": [1.0, 1.0]}
    )
    fig.subplots_adjust(left=0.114, right=0.978, wspace=0.42, top=0.772, bottom=0.195)
    headings(ax, "Robot logs, one-step memory", 18, "Error lower bound (%)", 3)
    y = np.arange(9)[::-1]
    ax.hlines(y, 100 * m["hash"], 100 * m["ordered"], color="#98a8ac", lw=1.6)
    for k, off, mark, c, t in [
        ("hash", 0.09, "o", BLUE, "Hash split"),
        ("ordered", -0.09, "D", INK, "Ordered split"),
    ]:
        ax.scatter(
            100 * m[k],
            y + off,
            s=22,
            marker=mark,
            color=c,
            edgecolor="white",
            lw=0.35,
            zorder=5,
            label=t,
        )
    ax.axvline(5, lw=1.1, ls=(0, (3, 2)), c=ORANGE)
    ax.set_yticks(y, list(LABELS.values()))
    ax.set_ylim(-0.59, 8.59)
    keyrow(ax)
    headings(bx, "Simulations with known error", 18, "Trajectory TV (%)", 3)
    order = ["matched", "history4", "drift", "history1"]
    y = np.arange(4)[::-1]
    for key, off, c, t in [
        ("plugin_V", 0.245, GREY, "Plug-in"),
        ("truth_V", 0, INK, "Truth"),
        ("fitted_lower", -0.245, BLUE, "Bound"),
    ]:
        yy = 100 * power.loc[order, key].values
        bx.barh(y + off, yy, height=0.185, color=c, label=t)
        bx.scatter(yy, y + off, marker="|", color=c, s=25, lw=1.1)
    bx.set_yticks(y, ["Correct", "4 steps", "Drift", "1 step"])
    bx.set_ylim(-0.49, 3.49)
    keyrow(bx, cols=3)
    emit(fig, "calibration")


def pct(x, digits=2):
    return f"{100 * x:.{digits}f}" if abs(x) > 1.0e-10 else "0"


def tables_robot():
    df = pd.read_csv(D / "power.csv")
    lines = []
    print("source trials", len(df))
    for mode in ("iid", "clustered"):
        for k in ("matched", "history1", "history4", "drift"):
            a = df.loc[(df["mode"] == mode) & (df.setting == k)]
            m = a.groupby("task").mean(numeric_only=True).median(numeric_only=True)
            count = lambda v: str(int(a[v].sum()))
            name = {
                "matched": "Matched",
                "history1": "1 step",
                "history4": "4 steps",
                "drift": "Drift",
            }[k]
            label = ("Independent" if mode == "iid" else "Grouped") if k == "matched" else ""
            lines.append(
                " & ".join(
                    [label, name]
                    + [
                        pct(m[j])
                        for j in (
                            "truth_V",
                            "truth_R",
                            "plugin_V",
                            "plugin_R",
                            "fitted_expected",
                            "fitted_lower",
                            "oracle_lower",
                        )
                    ]
                    + [count("fitted_reject"), count("shift_reject"), count("oracle_reject")]
                )
            )
    rows("known", lines)
    lines = []
    for key, lab in LABELS.items():
        a = df.loc[(df["mode"] == "clustered") & (df.setting == "history4") & (df.task == key)]
        m = a.mean(numeric_only=True)
        lines.append(
            " & ".join(
                [lab]
                + [
                    pct(m[j])
                    for j in (
                        "truth_V",
                        "truth_R",
                        "plugin_V",
                        "fitted_expected",
                        "fitted_lower",
                        "oracle_lower",
                    )
                ]
                + [str(int(a[j].sum())) for j in ("fitted_reject", "oracle_reject")]
            )
        )
    rows("tissue", lines)
    z = pd.read_csv(D / "replay-profile.csv")
    w = pd.read_csv(D / "ranking.csv").set_index("task")
    lines = []
    for key, lab in LABELS.items():
        fields = [
            lab,
            str(int(w.loc[key, "inverted"])),
            str(int(w.loc[key, "stable"])),
            pct(w.loc[key, "regret"]),
        ]
        for split in ["hash", "ordered"]:
            u = z[(z.task == key) & (z.split == split)].iloc[0]
            fields += [pct(u[c], 3) for c in ["held", "fixed54", "adapted54"]]
        lines.append(" & ".join(fields))
    rows("sens", lines)
    assert w["inverted"].sum() == 137 and w.stable.sum() == 45
    assert w.regret.gt(1.0e-8).sum() == 7
    assert df[["fitted_over", "oracle_over", "shift_over"]].values.max() == 0


def tables_pilots():
    df = pd.read_csv(D / "confirmation-summary.csv").set_index(["fit", "method"])
    names = {
        "R": "Best controller fit $R$",
        "C": "Recorded start $C$",
        "pair": "Independent pair",
        "original": "Full overlap penalty",
        "clipped": "Clipped event",
        "row": "Linear adjustment",
        "np": "Conditional likelihood ratio",
        "known": "Known policy",
        "match": "Agreement",
        "clone": "Clone (unprotected)",
    }
    out = []
    for k, v in names.items():
        fields = [v]
        for m in (2048, 8192):
            z = df.loc[(m, k)]
            fields += [pct(z[a]) for a in ["ref", "mean", "sd"]] + [str(int(z.reject))]
        out.append(" & ".join(fields))
    rows("confirm", out)
    x = pd.read_csv(D / "scenarios.csv")
    lines = []
    for (s, amt), a in x.groupby(["scenario", "amount"], sort=False):
        fields = [
            {
                "tolerance": "Radius (cm)",
                "offset": "Offset (cm)",
                "progress": "Progress (cm)",
                "command": r"Swap (\%)",
                "nominal": "Nominal",
                "flip": r"Flip (\%)",
            }[s],
            str(amt) if s != "nominal" else "--",
        ]
        for p in ["goal", "fair"]:
            r = a[a.policy == p].iloc[0]
            fields += [pct(r[j]) for j in ("R", "C", "V", "gap")]
        lines.append(" & ".join(fields))
    rows("screen", lines)
    s = pd.read_csv(D / "offset-scores.csv")
    lines = []
    for k in ["R", "C", "pair", "original", "clipped", "row", "np", "known"]:
        fields = [names[k]]
        for h in (0, -4):
            z = s[(s.shift_cm == h) & (s.method == k)].iloc[0]
            fields += [pct(z[j]) for j in ("expected", "raw", "lower")]
        lines.append(" & ".join(fields))
    rows("offset", lines)


def table_single():
    df = pd.read_csv(D / "single-scores.csv").set_index(["shift_cm", "method"])
    labels = {
        "R": "Best controller fit $R$",
        "C": "Recorded start $C$",
        **{"fixed" + str(i): "Fixed " + str(i) for i in (1, 2, 3, 4, 6, 8)},
        "scheduled": r"\textbf{Scheduled 1}",
        "clipped": "Probability, clipped",
        "np": "Probability, allocated",
    }
    lines = []
    for key, lab in labels.items():
        fields = [lab]
        for s in (0, -3, -4):
            r = df.loc[(s, key)]
            fields += [pct(r[j]) for j in ("mean", "lower", "all_lower")]
        lines.append(" & ".join(fields))
    rows("bits", lines)
    assert len(df) == 33
    for s in (0, -3, -4):
        z = df.loc[(s, "scheduled")]
        print("Scheduled result", s, "cm", z.lower, z.upper, z.all_difference)


def tables_diagnostics():
    pilot = pd.read_csv(D / "alternative-pilots.csv").set_index(["rule", "method", "shift_cm"])
    band = []
    for rule in ("neural", "linear", "coarse"):
        for method, label in [("scheduled", "Indexed"), ("fixed-band", "Pilot band")]:
            fields = [rule.title(), label]
            fields.extend(pct(pilot.loc[(rule, method, i), "lower"]) for i in (0, -3, -4))
            count = pilot.loc[(rule, method, -4), "flags"]
            fields.append("---" if count < 0 else f"{count:,}")
            band.append(" & ".join(fields))
    rows("band", band)
    choices = []
    for r in pd.read_csv(D / "decision-loss.csv").itertuples():
        fields = ["Nominal" if r.shift_cm == 0 else "$" + str(r.shift_cm) + "$ cm"]
        fields.extend(
            pct(getattr(r, k), 3)
            for k in ("predicted", "actual", "model_greedy", "oracle", "regret", "se")
        )
        choices.append(" & ".join(fields))
    rows("decision", choices)
    costs = pd.read_csv(D / "check-counts.csv").set_index(["n", "tolerance", "method"])
    lines = []
    for n in (8192, 65536):
        for u in (0.46, 0.49):
            r = costs.loc[(n, u, "fixed")]
            f = [
                f"{n:,}",
                f"{u:.2f}"[1:],
                str(int(r.needed_generated)),
                str(int(r.needed_recorded)),
            ]
            for kind in ("fixed", "uniform"):
                z = costs.loc[(n, u, kind)]
                f.append(f"{int(z.tested_k):,}" if z.attains else "---")
            lines.append(" & ".join(f))
    rows("costs", lines)


if __name__ == "__main__":
    robot()
    tables_robot()
    tables_pilots()
    table_single()
    tables_diagnostics()
