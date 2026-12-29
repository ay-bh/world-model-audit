"""Tabulate robot model comparisons and FetchPush results with repeated runs."""

from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import t

ROOT = Path(__file__).resolve().parents[1]
A = ROOT / "results" / "authority"
S = ROOT / "results" / "restarts"
ROWS = ROOT / "outputs" / "rows"
ROWS.mkdir(parents=True, exist_ok=True)


def row(*v):
    return " & ".join(map(str, v)) + r" \\"


def write(name, rows):
    (ROWS / f"{name}.tex").write_text("\n".join(rows) + "\n")


def pct(z, d=2):
    return f"{float(z) * 100:.{d}f}" if abs(z) > 1e-10 else "0"


def robot():
    b = pd.concat(pd.read_csv(f) for f in sorted(A.glob("*-feedback.csv")))
    b = b.query('model=="exact"').set_index("task")
    q = pd.read_csv(A / "direct-held-out.csv")
    assert len(q) == 432 and q.groupby(["task", "model", "design"]).size().max() == 1
    e = q.query('design=="depth4"')
    p = e.query('model=="lag4"').set_index("task")
    u = e.query('model=="lag1"').set_index("task")
    assert b.valid.abs().max() < 1e-10 and p.n.sum() == 1346 and p.windows.sum() == 297512
    assert sum(u.simultaneous > 0.05) == 7 and sum(p.simultaneous > 0.05) == 0
    assert q.query('model=="lag4"').passing.sum() == 0 and u.passing.sum() == 6
    assert (q.observed_gain - q.archive_R).max() < 1e-7 and (b.replay > b.held5).all()
    tasks = {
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
    rows = []
    for k, name in tasks.items():
        x = p.loc[k]
        y = b.loc[k]
        rows.append(
            row(
                name,
                x.n,
                f"{x.windows:,}",
                *map(
                    pct,
                    (
                        y.replay,
                        y.clone4,
                        y.held5,
                        x.archive_V,
                        x.archive_R,
                        x.observed_gain,
                        x.episode_lower,
                        u.loc[k, "simultaneous"],
                    ),
                ),
            )
        )
    write("tasks", rows)
    rows = []
    names = list(e.model.drop_duplicates())
    keys = [k for k in names if not k.startswith("gru")] + [
        f"gru{d}s{s}" for d in (2, 8, 32) for s in range(3)
    ]
    assert set(keys) == set(names)
    for key in keys:
        z = e[e.model == key]
        m = z[["archive_V", "archive_R", "observed_gain", "episode_lower", "simultaneous"]].median()
        label = {"marginal": "Marginal", "command": "Magnitude"}.get(key)
        if key.startswith("lag"):
            label = "History " + key[-1]
        elif key.startswith("gru"):
            label = "GRU " + key[3:-2] + ", seed " + key[-1]
        if key in ("lag0", "gru2s0", "gru8s0", "gru32s0"):
            rows.append(r"\midrule")
        assert label
        rows.append(row(label, *map(pct, m), z.passing.sum(), sum(z.simultaneous > 0.05)))
    write("models", rows)
    print(
        "archive medians",
        p[["archive_V", "archive_R", "observed_gain", "episode_lower"]].median().to_list(),
    )
    print("replay, clone, event", b[["replay", "clone4", "held5"]].agg(["min", "max"]).to_dict())


def simulated():
    d = pd.read_csv(S / "grid.csv", dtype={"shift": str}).set_index(["model", "shift", "policy"])
    assert len(d) == 28 and np.min(d.c - d.r) > -1e-6 and np.min(d.v - d.c) > -1e-6
    assert np.max(np.abs(d.gap - d.v + d.c)) < 1e-7
    rows = []
    gaps = []
    for name, title in [
        ("physics", "Mechanics"),
        ("blind", "Command only"),
        ("bin", "Progress"),
        ("mlp", "Network"),
    ]:
        if rows:
            rows.append(r"\midrule")
        for i in range(-2, 3):
            r = d.loc[name, str(i), "correct"]
            if r.v > 1e-6:
                gaps.append(r.gap)
            rows.append(
                row(
                    title if i == -2 else "",
                    "$%d$" % i,
                    "Feedback",
                    *map(pct, [r.r, r.c, r.v]),
                    pct(r.gap, 3),
                    pct(r.se_gap, 3),
                )
            )
    assert len(gaps) == 19
    print("ordinary median and maximum V-C", np.median(gaps), max(gaps))
    rows.append(r"\midrule")
    for name, title, k in [
        ("switch", "Mechanics, reversed", "0"),
        ("crossed", "Network, reversed", "0"),
        ("mlp", "Network, central", "center"),
        ("mlp", "Network, extremes", "wide"),
    ]:
        for a in ("correct", "flat"):
            r = d.loc[name, k, a]
            rows.append(
                row(
                    title if a == "correct" else "",
                    0 if k == "0" else r"--",
                    "Feedback" if a == "correct" else "Fair",
                    *map(pct, [r.r, r.c, r.v]),
                    pct(r.gap, 3),
                    pct(r.se_gap, 3),
                )
            )
    write("grid", rows)
    z = pd.read_csv(S / "fresh" / "summary.csv")
    v = pd.read_csv(S / "fresh" / "reference.csv")
    assert len(v) == 4096 and len(z) == 140 and abs(v.v.mean() - z.bankV.mean()) < 1e-7
    y = z.pivot(index="pilot", columns="method", values="direct")
    delta = y.pair - y.C
    assert sum(delta > 0) == 5 and y.to_numpy().max() < 0.05
    print("fresh reference", v.mean().to_dict(), v.gap.sem())
    print(
        "direct difference",
        delta.mean(),
        t.interval(0.95, len(delta) - 1, loc=delta.mean(), scale=delta.sem()),
    )
    diff = z.pivot(index="pilot", columns="method", values="greater5")
    dv = diff.pair - diff.C
    print(
        "resampled .05 difference",
        dv.mean(),
        t.interval(0.95, len(dv) - 1, loc=dv.mean(), scale=dv.sem()),
    )
    rows = []
    for k, name in [
        ("R", r"One run, $R$"),
        ("C", r"One run, $C$"),
        ("pair", "Pair"),
        ("probability", "Logged probability"),
        ("match", "Agreement"),
        ("policy", "Known rule"),
        ("clone", "Clone (unprotected)"),
    ]:
        if k == "policy":
            rows.append(r"\midrule")
        x = z[z.method == k]
        assert len(x) == 20 and x.exceedsV.max() == 0
        rows.append(
            row(
                name,
                *map(
                    pct,
                    [
                        x.mean_score.mean(),
                        x.direct.mean(),
                        x.direct.median(),
                        x.direct.std(ddof=1),
                        x.bankmean.mean(),
                        x.greater1.mean(),
                        x.greater2.mean(),
                    ],
                ),
                pct(x.greater5.mean(), 3),
            )
        )
    write("fresh", rows)
    cl = pd.read_csv(S / "fresh" / "classifier.csv")
    assert len(cl) == 20 and (cl.draw_sets == 256).all()
    assert int((cl.exceed05 * cl.draw_sets).sum()) == 3
    assert abs(cl.analytic.mean() - y.policy.mean()) < 1e-8
    print("classifier", cl.draw_mean.mean(), cl.draw_mean.std(ddof=1))
    x = pd.read_csv(S / "decision-control.csv")
    assert x.loc[x.case != "invalid_pair", "over"].max() <= 0.00147
    assert x.query("case=='invalid_pair' and budget==8192").over.item() == 1
    r = x.query("case=='positive'").pivot(index="budget", columns="method", values="reject_count")
    methods = ["single", "paired", "logged", "bit"]
    assert list(r.loc[8192, methods]) == [0, 8172, 8192, 468]
    write("power", [row(f"{n:,}", *[f"{s[k]:,}" for k in methods]) for n, s in r.iterrows()])


if __name__ == "__main__":
    robot()
    simulated()
