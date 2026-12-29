"""Plot how sample size and inspection budget affect shortfall at fixed power."""

from pathlib import Path
import math
import numpy as np
from scipy.stats import beta, binom
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager

SANS = next(
    f
    for f in ["Arial", "Helvetica", "Liberation Sans", "DejaVu Sans"]
    if f in {x.name for x in font_manager.fontManager.ttflist}
)

ROOT = Path(__file__).resolve().parents[2]
ETA = 0.025


def penalty(k):
    assert k >= 2 and k % 2 == 0
    return 2 * k / (k + 2) * (-math.expm1(math.log(ETA) / k)) / 0.9999


def sampling_cost(n):
    j = int(binom.ppf(0.20, n, 0.875))
    if binom.sf(j, n, 0.875) >= 0.80:
        j += 1
    assert binom.sf(j - 1, n, 0.875) >= 0.80 > binom.sf(j, n, 0.875)
    lo = beta.ppf(ETA, j, n + 1 - j)
    assert abs(binom.sf(j - 1, n, lo) - ETA) < 2e-10
    return 0.875 - lo


def endpoint(n, k):
    return max(0.0, 0.5 - sampling_cost(n) - penalty(k))


def plot():
    for n, k, u in ((8192, 248, 0.46), (65536, 200, 0.46), (65536, 1158, 0.49)):
        assert endpoint(n, k) > u >= endpoint(n, k - 2)
    assert endpoint(8192, 8192) <= 0.49
    size = [4096, 16384, 65536, 262144]
    ks = np.arange(64, 4097, 2)
    color = "#000000"
    plt.rcParams.update(
        {
            "font.family": SANS,
            "font.size": 10.4,
            "pdf.fonttype": 42,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.spines.left": False,
            "axes.spines.bottom": False,
            "text.color": color,
            "axes.labelcolor": color,
            "xtick.color": color,
            "ytick.color": color,
        }
    )
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.72, 2.47), gridspec_kw={"width_ratios": [1.52, 1]})
    fig.subplots_adjust(top=0.81, bottom=0.245, left=0.081, right=0.978, wspace=0.28)
    for x in (a, b):
        x.set_axisbelow(True)
        x.grid(axis="y", color="#d8e0e7", linewidth=0.7)
        x.tick_params(length=0)
    a.set_title("Shortfall at 80% power", loc="left", fontsize=11.5, pad=10)
    a.set_xscale("log", base=2)
    a.set_yscale("log", base=2)
    for n, c, marker in zip(size, ["#d9743f", "#8a6fb0", "#1b6fb5", color], ["v", "D", "s", "o"]):
        v = 100 * (sampling_cost(n) + np.array([penalty(k) for k in ks]))
        a.plot(ks, v, color=c, lw=1.5, marker=marker, markevery=[96, 480, 2016], ms=4, mfc="white")
        a.annotate(
            f"n = {n:,}",
            (4096, v[-1]),
            xytext=(7, 0),
            textcoords="offset points",
            color=color,
            ha="left",
            va="center",
            fontsize=9.2,
        )
    a.set_xlim(53, 21370)
    a.set_ylim(0.29, 16)
    a.set_xticks([64, 256, 1024, 4096], ["64", "256", "1,024", "4,096"])
    a.set_yticks([0.5, 1, 2, 4, 8, 16], ["0.5", "1", "2", "4", "8", "16"])
    a.set_ylabel("Percentage points", labelpad=4)
    a.set_xlabel("Inspected runs", labelpad=5)
    b.set_title("Inspection term alone", loc="left", fontsize=11.5, pad=10)
    budgets = [128, 256, 512, 1024, 2048]
    amounts = [100 * penalty(k) for k in budgets]
    b.bar(np.arange(5), amounts, color="#1b6fb5", width=0.62)
    b.set_ylim(0, 6.7)
    for i, v in enumerate(amounts):
        b.text(i, v + 0.16, f"{v:.2f}", fontsize=9.8, ha="center")
    b.set_xticks(range(5), [f"{k:,}" for k in budgets], fontsize=9.4)
    b.set_yticks([0, 2, 4, 6])
    b.set_xlabel("Inspected runs", labelpad=5)
    fig.savefig(ROOT / "outputs/fig/rate.pdf", metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)
    for n in size:
        print(
            "sample size", n, "sampling cost (percentage points)", round(100 * sampling_cost(n), 8)
        )
    for k in budgets:
        print("inspected", k, "inspection cost (percentage points)", round(100 * penalty(k), 8))


if __name__ == "__main__":
    plot()
