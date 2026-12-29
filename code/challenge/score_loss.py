"""Separate score losses from event choice, controller fitting and rounding."""

from pathlib import Path
import numpy as np
import pandas as pd
from only_budget import net, grid, policy, TRAIN, N, K
from budget_data import ROOT, NR, OUT, rule, SEED
from offset_eval import candidate, kernel

AX = (1, 2, 3)


def positive(x):
    return x.clip(min=0.0)


def by_scene(x):
    return x.sum(AX)


def decompose(p, q, pi, g, f, t):
    d = net.dist(pi)[:, :, :, None]
    h = net.dist(g)[:, :, :, None]
    lo = np.minimum(d, h)
    right = t[np.searchsorted(t, np.maximum(d, h), side="left")]
    projected = d * h / right
    assert np.max(projected - lo) < 1.0e-12 and np.min(projected) >= 0.0
    surplus = positive(p - q)
    wrong = surplus - f * (p - q)
    event = by_scene(lo * wrong)
    action = by_scene(positive(d - h) * surplus + positive(h - d) * q * f)
    grid_cost = by_scene((lo - projected) * f * p)
    V = by_scene(d * surplus)
    mean = by_scene(f * (p * projected - q * h))
    tau = 0.5 * by_scene(p * abs(d - h))
    regret = by_scene(h * wrong)
    mesh = np.diff(t).max()
    assert np.allclose(V - mean, event + action + grid_cost, rtol=0.0, atol=1.0e-12)
    assert np.min([event, action, grid_cost]) >= -1.0e-12
    assert np.max(event + action - regret - 2 * tau) < 1.0e-12
    assert np.max(grid_cost - mesh * by_scene(p)) < 1.0e-12
    return dict(
        V=V,
        score=mean,
        event=event,
        action=action,
        rounding=grid_cost,
        tau=tau,
        surrogate_event=regret,
        mesh_bound=mesh * by_scene(p),
    )


def run(s):
    src = np.load(ROOT / f"ordinary-{s}.npz")
    folder = ROOT / f"isolated-{s}"
    orig = src["x"]
    rec = src["records"].astype(int)
    ref = np.load(ROOT / "reference.npz")
    x = ref["x"]
    both = np.r_[orig, x]
    inputs = net.inputs(both)
    q = candidate(x)
    assert q.shape == (NR, 2, 2, 2) and np.allclose(q.sum((1, 3)), 1.0)
    pi = rule(x, s)
    model = np.load(folder / "budget-model.npz")
    alternatives = {}
    for key in ("linear", "interaction"):
        z = policy(both, rec, key == "interaction")
        assert np.max(abs(z[:N] - model[key])) < 1.0e-10
        alternatives[key] = z[N:]
    records = []
    net.FIT_SEED = SEED + 290 + s
    for j, cm in enumerate((0, -3, -4)):
        p = kernel(ref["law"], j)
        pred, neural = net.pilot(
            inputs[:TRAIN], inputs[TRAIN:], rec[:TRAIN, 0], rec[:TRAIN, 1], rec[:TRAIN, j + 2]
        )
        saved = np.load(folder / f"budget-fit-{j}.npz")
        for a, b in ((saved["p"], pred[:N]), (saved["gamma"], neural[:N])):
            assert np.max(abs(a - b)) < 2.0e-6 and np.allclose(a, b, rtol=2.0e-6, atol=2.0e-7)
        assert np.array_equal(saved["p"] > model["q"], pred[:N] > model["q"])
        alternatives["neural"] = neural[N:]
        event = pred[N:] > q
        for key, u in alternatives.items():
            g = u.clip(0.05, 0.95)
            fit = pred[N:] * net.dist(g)[:, :, :, None]
            e = 0.5 * by_scene(abs(fit - p * net.dist(pi)[:, :, :, None]))
            for k in (256, 512, 1024, 2048, 4096):
                z = decompose(p, q, pi, g, event, grid()[:: K // k])
                assert np.max(z["tau"] - 2 * e) < 1.0e-12
                assert np.max(z["surrogate_event"] - 2 * (z["tau"] + e)) < 1.0e-12
                row = dict(policy=s, shift_cm=cm, rule=key, k=k)
                for nm, v in dict(**z, fit_error=e).items():
                    row[nm] = v.mean()
                    row[nm + "_se"] = v.std(ddof=1) / np.sqrt(NR)
                records.append(row)
    return records


if __name__ == "__main__":
    primary = pd.read_csv(OUT / "budget-scores.csv")
    reference = pd.read_csv(OUT / "budget-reference.csv")
    result = pd.DataFrame(run(0) + run(1))
    result = result.merge(
        primary.loc[primary.risk == 0.025, ["policy", "shift_cm", "rule", "k", "lower"]],
        on=["policy", "shift_cm", "rule", "k"],
        validate="one_to_one",
    )
    result["residual"] = result.score - result.lower
    verify = result.merge(reference, on=["policy", "shift_cm"], validate="many_to_one")
    assert len(verify) == 90 and np.max(abs(verify.V_x - verify.V_y)) < 1.0e-10
    result.to_csv(OUT / "score-loss.csv", index=False)
    print(
        result.query("k==4096 and shift_cm in (0,-4)")[
            [
                "policy",
                "shift_cm",
                "rule",
                "V",
                "event",
                "action",
                "rounding",
                "score",
                "lower",
                "residual",
            ]
        ]
        .round(6)
        .to_string(index=False)
    )
