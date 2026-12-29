"""Recheck controller access comparisons and examples of upper bounds."""

from pathlib import Path
import math
import numpy as np
import pandas as pd
from scipy.special import expit, softmax

root = Path(__file__).resolve().parents[2]
cart = root / "results/challenge"
reach = root / "results/revision"


def aggregates():
    print("Sample summaries in percentage points, individual and adjusted risk distinguished.")
    c = pd.read_csv(cart / "decision-comparison.csv").query("kind=='reduced'")
    v = pd.read_csv(reach / "ordinary/bounds.csv").query("model=='reduced' and run>0")
    for title, chart, metric in [
        ("CartPole 24 refits", c, "decision"),
        ("CartPole fixed fit, 24 new validation sets", v, "decision_bit"),
    ]:
        for a, t in chart.groupby("risk"):
            x = t[metric].to_numpy() * 100
            assert len(x) == 24
            print(
                title,
                "risk",
                a,
                "mean, range, above five:",
                x.mean(),
                x.min(),
                x.max(),
                (x > 5).sum(),
            )
    row = v.loc[v.level == "individual", "decision_report"].to_numpy() * 100
    assert len(row) == 24
    print(
        "24 fixed-fit validation sets, known final input mean and range",
        row.mean(),
        row.min(),
        row.max(),
    )
    assert np.isclose(row.mean(), 10.39, atol=0.005)
    a = pd.read_csv(cart / "decision-controls.csv").query("kind=='reduced'")
    assert len(a) == 24
    print(
        "First reduced fit, 4096 products, 4096 comparisons, known floor",
        100 * a.iloc[0].full,
        100 * a.iloc[0].indexed,
        100 * a.iloc[0].known_floor,
    )
    assert (a.full > a.indexed).all()
    assert (a.known_floor > a.indexed).sum() == 23
    print("CartPole across 24 refits at primary risk:")
    for k in ["indexed", "full", "known_floor", "final_known"]:
        z = a[k].to_numpy() * 100
        print(k, z.mean(), z.min(), z.max(), "number exceeding bits", sum(z > a.indexed * 100))
    assert abs(a.full.mean() - 0.09078444170391103) < 1e-7
    assert abs(a.indexed.mean() - 0.07064305680093131) < 1e-7
    assert abs(v.loc[v.level == "individual", "decision_bit"].mean() - 0.06773549175504999) < 1e-7
    print(
        "CartPole first fit: trajectory gap",
        100 * (c.iloc[0].V - c.iloc[0].C),
        "certified excess",
        100 * (c.iloc[0].trajectory - c.iloc[0].Cupper),
    )
    print("Trajectory gap across two FetchPush series, points:")
    grid = pd.read_csv(root / "results/restarts/grid.csv")
    normal = grid.loc[
        grid.model.isin(["physics", "blind", "bin", "mlp"])
        & grid["shift"].isin(["-2", "-1", "0", "1", "2"])
        & (grid.policy == "correct")
    ]
    assert len(normal) == 20
    assert abs(normal.gap.median() - 0.005173483255099994) < 1e-7
    print(
        "20 standard conditions, median, min and max",
        100 * normal.gap.median(),
        100 * normal.gap.min(),
        100 * normal.gap.max(),
    )
    print("19 nonzero conditions, median", 100 * normal.loc[normal.v > 1.0e-6, "gap"].median())
    alt = pd.read_csv(cart / "scenarios.csv")
    print("exploratory grid", len(alt), 100 * alt.gap.median(), 100 * alt.gap.max())
    print("Lower limit on tau, n=262144 and k=4096")
    tau = 221 / 256
    k = 4096
    n = 262144
    print("inspection terms", tau / (160 * k), 80 / k, "ratio", 12800 / tau)
    print(
        "both terms max lower and sum upper",
        max(tau / (160 * k), tau / (20 * math.sqrt(n))),
        6 / math.sqrt(n) + 80 / k,
    )


def reach_test():
    theta = dict(np.load(reach / "candidate_weights.npz"))
    c = np.load(reach / "validation.npz")
    x = c["x"]
    rec = c["r"].astype(int)

    def affine(a, key):
        return a @ theta[key + ".weight"].T + theta[key + ".bias"]

    def value(x, r):
        h = np.tanh(affine(x / 0.15, "state"))
        p = np.ones(len(h))
        for i in range(4):
            o = r[:, 2 * i]
            a = r[:, 2 * i + 1]
            inp = np.hstack((np.eye(4)[o], np.eye(2)[a]))
            rh, zh, nh = np.split(h @ theta["gru.weight_hh"].T + theta["gru.bias_hh"], 3, axis=1)
            rx, zx, nx = np.split(inp @ theta["gru.weight_ih"].T + theta["gru.bias_ih"], 3, axis=1)
            g = expit(zh + zx)
            h = g * h + (1 - g) * np.tanh(nx + expit(rx + rh) * nh)
            t = r[:, 2 * i + 2]
            p *= (
                softmax(affine(h, "next"), axis=1)[np.arange(len(h)), t]
                if i < 3
                else expit((2 * t - 1) * affine(h, "success").ravel())
            )
        return p

    q = np.concatenate([value(x[j : j + 4096], rec[j : j + 4096]) for j in range(0, len(x), 4096)])
    cmp = np.load(reach / "blind_tree.npz")["q_path"]
    assert np.max(np.abs(q - cmp)) < 2e-9, (np.max(np.abs(q - cmp)), x.dtype)
    print("FetchReach max validation row reconstruction difference", np.max(np.abs(q - cmp)))
    tv = (1 - q).mean()
    assert len(q) == 262144 and abs(tv - 0.07683013498945371) < 2.0e-9
    assert abs(tv - math.sqrt(math.log(40) / (2 * len(q))) - 0.0741775929665228) < 2.0e-9
    print(
        "Validation TV assuming deterministic responses",
        tv,
        "n",
        len(q),
        "SE",
        np.std(q, ddof=1) / math.sqrt(len(q)),
    )
    for alpha in [0.025]:
        m = math.sqrt(-math.log(alpha) / (2 * len(q)))
        print(
            "one-sided Hoeffding risk",
            alpha,
            "margin",
            m,
            "lower for deterministic model of reality",
            tv - m,
            "upper w/o determinism",
            tv + m,
        )
    print(
        "Independent reference lower, from saved q only",
        (1.0 - np.load(reach / "reference_tree.npz")["q_path"]).mean()
        - math.sqrt(math.log(2 * 16 / 0.05) / (2 * 32768)),
    )


def upper_examples():
    bank = cart / "decisions/primary"
    logs = np.load(bank / "logs.npz")
    x = logs["x"][65536:]
    obs = logs["records"][65536:].astype(int)
    bins = np.clip(((x + 0.06) * 64 / 0.12).astype(int), 0, 63)
    key = obs @ np.array([16, 8, 4, 2, 1])
    for label, q in zip(("Reduced", "History"), np.load(bank / "models.npz")["q"]):
        score = (1 - q[bins, key]).mean()
        if label == "History":
            assert len(x) == 262144 and abs(score - 0.6325705629514574) < 2.0e-9
        print(
            "CartPole",
            label,
            "mean 1-q and nominal upper",
            score,
            score + math.sqrt(math.log(40) / (2 * len(x))),
        )


def cart_test():
    x = np.random.default_rng(np.random.SeedSequence([190651702, 0])).uniform(-0.06, 0.06, 65536)
    wvals = 3 * np.arange(-6, 7, dtype=float) / 20
    h = (wvals > 0).astype(int)
    right = 0.5 + 0.12 * np.where(x[:, None] >= 0, 1, -1) + np.where(h == 1, 0.12, -0.12)[None, :]

    def rollout(a, b):
        t = np.broadcast_to(x[:, None], right.shape)
        w = np.broadcast_to(wvals[None, :], right.shape)
        alive = True
        for j in range(12):
            s, c = np.sin(t), np.cos(t)
            force = (a if j < 4 else b) * 20.0 - 10.0
            rate = (9.8 * s - c * (force + 0.05 * s * w * w) / 1.1) / (
                0.5 * (4 / 3 - 0.1 * c * c / 1.1)
            )
            t, w = t + 0.02 * w, w + 0.02 * rate
            alive = alive & (abs(t) <= math.pi / 15)
            if j == 3:
                o = (t >= 0).astype(int)
        success = alive & (abs(t) < math.pi / 45)
        return o, success

    cand = np.load(cart / "decisions/primary/models.npz")["q"][0].reshape(64, 2, 2, 2, 2, 2)
    vals = cand[..., 1] / cand.sum(-1)
    candact = vals.argmax(-1)
    act = candact[0, 0, 0, :]
    assert (candact == act[None, None, None, :]).all()
    mass = np.zeros((2, 2))
    total = np.zeros(2)
    histbest = 0
    for a in (0, 1):
        o, y0 = rollout(a, 0)
        o1, y1 = rollout(a, 1)
        assert np.array_equal(o, o1)
        weights = (right if a else 1 - right) / right.size
        for oo in (0, 1):
            total[oo] += weights[o == oo].sum()
            for hh in (0, 1):
                cond = weights * (o == oo) * (h[None, :] == hh)
                for b, y in enumerate((y0, y1)):
                    mass[oo, b] += (cond * y).sum()
                histbest += np.maximum((cond * y0).sum(axis=1), (cond * y1).sum(axis=1)).sum()
    print(
        "CartPole empirical reference push success by tilt and final action", mass / total[:, None]
    )
    print("reduced model argmax", act, "conditional optimum", mass.argmax(1))
    reported = mass[np.arange(2), act].sum()
    print(
        "model choice, best using only O, best with recorded history, loss",
        reported,
        mass.max(1).sum(),
        histbest,
        histbest - reported,
    )
    assert (act == mass.argmax(1)).all()
    assert abs(histbest - reported - 0.11230633075420673) < 1e-9


if __name__ == "__main__":
    aggregates()
    reach_test()
    upper_examples()
    cart_test()
