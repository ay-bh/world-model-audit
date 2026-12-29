"""Find the ordinary-log limit on decision loss under an action probability floor."""

from pathlib import Path
from itertools import product
import numpy as np
from scipy.optimize import linprog
import pandas as pd
from decision_data import at, BASE, GROUPS, OUT
from pole_mechanics import feedback
from pole_audit import interval


# Success and failure masses are (a, c) for the alternative and (d, b) for the model.
def value(a, c, b, d, l, u):
    return np.maximum(
        0.0, np.maximum(a / u, 1.0 - c / l) - np.minimum(d / (1.0 - u), 1.0 - b / (1.0 - l))
    )


def verify(n=2500):
    rng = np.random.default_rng(72406)
    worst = 0.0
    for j in range(n):
        if j % 5 == 0:
            l, u = 0.25, 0.75
        else:
            l, u = sorted(rng.uniform(0.005, 0.995, 2))
            if j % 13 == 0:
                u = l
        cols = np.array(list(product((l, u), (0.0, 1.0), (0.0, 1.0))))
        e, s, t = cols.T
        q = np.array([e * s, e * (1 - s), (1 - e) * (1 - t), (1 - e) * t])
        wt = rng.dirichlet(np.ones(8))
        if j % 2:
            wt[: j % 7 + 1] = 0.0
            wt /= wt.sum()
        z = q @ wt
        true = value(*z, l, u)
        ans = linprog(
            np.maximum(s - t, 0.0),
            A_eq=q,
            b_eq=z,
            bounds=(0.0, None),
            method="highs",
            options={"primal_feasibility_tolerance": 1.0e-9, "dual_feasibility_tolerance": 1.0e-9},
        )
        assert ans.success
        worst = max(worst, abs(true - ans.fun))
        assert worst < 1e-7, (true, ans.fun, l, u, z)
        if l == u:
            continue
        a, c, b, d = z
        high = ((a + c - l) / (u - l)).clip(0.0, 1.0)
        low = 1.0 - high
        sh = min(high, a / u)
        sl = (a - u * sh) / l
        fl = min(low, b / (1 - l))
        fh = (b - (1 - l) * fl) / (1 - u)
        assert min(sh, sl, fl, fh, high - sh, low - sl, low - fl, high - fh) > -1e-9
        assert abs(max(0.0, sh + fh - high) + max(0.0, sl + fl - low) - true) < 1.0e-9
    print("Independent bounded-propensity LP checks", n, "max error", worst)


def sample(i):
    bank = np.load(BASE / "profiles.npz")
    x, p, rev = bank["x"], bank["p"], bank["rev"]
    u, v = feedback(x)
    k = (
        np.load(at(i) / "models.npz")["q"][0][interval(x)]
        .reshape(len(x), 8, 2, 2)[..., 1]
        .argmax(-1)
    )
    data = p.reshape(len(x), 8, 2, 2)
    acc = np.zeros((len(x), 8, 4))

    for j in range(8):
        h, a, o = j // 4, j // 2 % 2, j % 2
        w = u[:, h] if a else 1.0 - u[:, h]
        d = k[:, j]
        row = np.arange(len(x))
        e = np.where(d == 0, v[o], 1.0 - v[o])
        acc[:, j, 0] = data[row, j, 1 - d, 1] * e * w
        acc[:, j, 1] = data[row, j, 1 - d, 0] * e * w
        acc[:, j, 2] = data[row, j, d, 0] * (1 - e) * w
        acc[:, j, 3] = data[row, j, d, 1] * (1 - e) * w
    assert np.max(abs(acc.sum((1, 2)) - 1.0)) < 1.0e-10
    a, c, b, d = [v.copy() for v in np.moveaxis(acc, 2, 0)]
    total = a + c + b + d
    loss = (
        np.maximum(
            0.0,
            np.divide(a * total, a + c, out=np.zeros_like(a), where=(a + c) > 0)
            - np.divide(d * total, b + d, out=np.zeros_like(d), where=(b + d) > 0),
        )
    ).sum(-1)
    out = []
    for eta in (0.0, 0.000001, 0.01, 0.05, 0.1, 0.15, 0.20, 0.25, 0.28):
        if eta == 0.0:
            arr = np.zeros(len(x))
        else:
            alt = np.maximum(a / (1.0 - eta), total - c / eta)
            own = np.minimum(d / eta, total - b / (1.0 - eta))
            arr = np.maximum(0.0, alt - own).sum(1)
        assert np.max(arr - loss) < 1.0e-10
        out.append(
            dict(
                replicate=i,
                eta=eta,
                boundary=arr[rev].mean(),
                se=arr[rev].std(ddof=1) / np.sqrt(len(rev)),
                loss=loss[rev].mean(),
            )
        )
    assert np.diff([r["boundary"] for r in out]).min() > -1e-10
    return out


if __name__ == "__main__":
    verify()
    frame = pd.DataFrame([one for i in range(1, GROUPS + 1) for one in sample(i)])
    ref = (
        pd.read_csv(OUT / "decision-reference.csv")
        .query("kind=='reduced'")
        .sort_values("replicate")
    )
    assert np.max(abs(ref.loss.to_numpy() - frame.query("eta==0").loss.to_numpy())) < 1.0e-10
    frame.to_csv(OUT / "decision-floor.csv", index=False)
    print(frame.groupby("eta").boundary.agg(["mean", "min", "max"]).to_string())
