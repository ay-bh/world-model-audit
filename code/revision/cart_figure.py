"""Plot CartPole decision bounds across refits and fresh validation sets."""

from pathlib import Path
import numpy as np, pandas as pd, matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager

SANS = next(
    f
    for f in ["Arial", "Helvetica", "Liberation Sans", "DejaVu Sans"]
    if f in {x.name for x in font_manager.fontManager.ttflist}
)
ROOT = Path(__file__).resolve().parents[2]
BLUE, GREY, INK = "#1B6FB5", "#7C8894", "#000000"
plt.rcParams.update(
    {
        "font.family": SANS,
        "font.size": 9.2,
        "pdf.fonttype": 42,
        "text.color": INK,
        "axes.labelcolor": INK,
        "xtick.color": INK,
        "ytick.color": INK,
    }
)


def data():
    c = (
        pd.read_csv(ROOT / "results/challenge/decision-controls.csv")
        .query('kind=="reduced"')
        .sort_values("replicate")
    )
    f = pd.read_csv(ROOT / "results/revision/ordinary/bounds.csv")
    a = f[(f.run > 0) & (f.model == "reduced") & (f.level == "individual")].sort_values("run")
    ref = (
        pd.read_csv(ROOT / "results/challenge/decision-reference.csv").query('kind=="reduced"').loss
    )
    assert ref.nunique() == 1
    rows = [
        ("4,096 comparisons", c.indexed, True),
        ("4,096 exact products", c.full, False),
        ("Both final probabilities at least .25", c.known_floor, False),
        ("All final probabilities and a .25 floor", c.final_known, False),
        ("4,096 comparisons", a.decision_bit, True),
        ("Last push depends only on tilt", a.decision_report, False),
    ]
    assert all(len(v) == 24 and v.notna().all() for _, v, _ in rows)
    return rows, 100 * ref.iloc[0]


def draw():
    rows, loss = data()
    y = [5.9, 4.9, 3.9, 2.9, 1.1, 0.1]
    fig, ax = plt.subplots(figsize=(6.35, 2.15))
    fig.subplots_adjust(left=0.375, right=0.985, top=0.90, bottom=0.185)
    ax.set_axisbelow(True)
    ax.grid(axis="x", color="#C9D1D8", lw=0.6, ls=(0, (4, 3)))
    ax.axvline(5, color=INK, lw=0.9, ls=(0, (2, 2)))
    ax.axvline(loss, color=INK, lw=1.3)
    rng = np.random.default_rng(3)
    for yy, (name, v, hot) in zip(y, rows):
        v = 100 * v.to_numpy()
        col = BLUE if hot else GREY
        ax.scatter(v, yy + rng.uniform(-0.2, 0.2, 24), s=11, color=col, alpha=0.75, lw=0, zorder=3)
        ax.plot([v.mean()] * 2, [yy - 0.36, yy + 0.36], color=INK, lw=1.4, zorder=4)
        ax.text(12.75, yy, f"{v.mean():.2f}", ha="center", va="center")
        ax.text(-0.25, yy, name, ha="right", va="center")
    for yy, t in [(6.62, "24 independent refits"), (1.82, "24 new validation sets, fits fixed")]:
        ax.text(-0.25, yy, t, ha="right", va="center", style="italic")
    ax.text(5, 6.75, "tolerance", ha="center", va="bottom")
    ax.text(loss + 0.35, 6.75, f"reference loss {loss:.2f}", ha="right", va="bottom")
    ax.text(12.75, 6.75, "mean", ha="center", va="bottom")
    ax.set_xlim(0, 13.2)
    ax.set_ylim(-0.45, 6.65)
    ax.set_yticks([])
    ax.set_xticks(range(0, 13, 2))
    ax.set_xlabel("Lower bound on decision loss (percentage points)")
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_linewidth(0.7)
    ax.tick_params(axis="x", length=3, width=0.7)
    fig.savefig(ROOT / "outputs/fig/cart.pdf", metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    draw()
