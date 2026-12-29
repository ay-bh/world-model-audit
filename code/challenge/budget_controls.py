"""Compare ways to use the same number of controller inspections in FetchPush."""

import numpy as np
import pandas as pd
from budget_data import ROOT, NP, NV, K, OUT, rule
from sparse import endpoints, policy_rows
from pilot_check import scaled_band


def band(q, e, g, center, o, a, y, true):
    i = np.arange(len(q))
    w = q[:, :, :, 0].sum(2) + q[:, :, :, 1].sum(2)
    assert np.min(w) > 0.0
    u = (e * q).sum(-1) / w[:, :, None]
    target = (u * policy_rows(g)).sum(-1)
    price = (target * w).sum(1)
    hit = e[i, o, a, y].astype(float)
    v = u[i, o, :]
    c = center[i, o]
    flag = np.abs(c - true) > 0.01
    low = np.maximum(0.0, c - 0.01)
    high = np.minimum(1.0, c + 0.01)
    worst = np.maximum(v[:, 0] + low * (v[:, 1] - v[:, 0]), v[:, 0] + high * (v[:, 1] - v[:, 0]))
    full = v.max(1)
    cost = target[i, o]

    def ratio(bound):
        return np.minimum(1.0, np.divide(cost, bound, out=np.ones(len(bound)), where=bound > 0.0))

    si = ratio(worst)
    sf = ratio(full)
    factor = np.where(flag, sf, si)
    assert np.max(factor * (v[:, 0] + true * (v[:, 1] - v[:, 0])) - cost) < 1.0e-12
    assert np.max(sf - si) < 1.0e-12
    debit = np.maximum(0.0, (si - sf) * hit * flag)
    base = hit * si - price
    if np.array_equal(center, g):
        assert np.max(abs(base - debit - scaled_band(q, e, g, o, a, y, flag, 0.01))) < 1.0e-11
    return base, debit[:K], int(flag[:K].sum())


def evaluate(s):
    loc = ROOT / f"isolated-{s}"
    cached = np.load(loc / "budget-model.npz")
    q = cached["q"]
    data = np.load(ROOT / f"ordinary-{s}.npz")
    x = data["x"][NP:]
    rec = data["records"][NP:].astype(int)
    o, a = rec[:, :2].T
    i = np.arange(NV)
    true = rule(x, s)[i, o]
    d = np.where(a, true, 1.0 - true)
    result = []
    for j, cm in enumerate((0, -3, -4)):
        saved = np.load(loc / f"budget-fit-{j}.npz")
        e = (saved["p"] > q).astype(float)
        y = rec[:, 2 + j]
        est = {name: cached[name].clip(0.05, 0.95) for name in ("linear", "interaction")}
        est["neural"] = saved["gamma"].clip(0.05, 0.95)
        for target, g in est.items():
            hit = e[i, o, a, y]
            prod = np.where(a, g[i, o], 1.0 - g[i, o])
            price = (q * e * policy_rows(g)[:, :, :, None]).sum((1, 2, 3))

            def collect(method, base, debit, count):
                assert base.min() >= -1.0 - 1.0e-10 and base.max() <= 1.0 + 1.0e-10
                assert np.min(debit) >= 0 and np.max(debit) <= 1.0 + 1.0e-10
                for risk in (0.025, 0.05 / 96):
                    l, u, t = endpoints(base, debit, 1.0, risk)
                    result.append(
                        dict(
                            policy=s,
                            shift_cm=cm,
                            rule=target,
                            log=method,
                            k=K,
                            flags=count,
                            risk=risk,
                            base=base.mean(),
                            debit=debit.mean(),
                            ordinary=l,
                            penalty=u,
                            lower=t,
                        )
                    )

            collect("full", hit - price, (hit * np.maximum(0.0, 1.0 - prod / d))[:K], -1)
            for key, center in est.items():
                collect(key, *band(q, e, g, center, o, a, y, true))
    return result


if __name__ == "__main__":
    score = pd.read_csv(OUT / "budget-scores.csv")
    dis = pd.DataFrame(evaluate(0) + evaluate(1))
    assert len(dis) == 144
    keys = ["policy", "shift_cm", "rule", "k"]

    for tab in [score, dis]:
        tab["individual"] = tab.risk > 0.01
    x = dis.merge(
        score[keys + ["individual", "lower", "upper", "joint"]].rename(
            columns={"lower": "indexed"}
        ),
        on=keys + ["individual"],
        validate="many_to_one",
    )
    assert len(x) == 144
    x["gap"] = x.lower - np.where(x.individual, x.upper, x.joint)
    x.to_csv(OUT / "budget-controls.csv", index=False)
    print(
        x.loc[x.individual & (x.shift_cm == -4)]
        .pivot(index=["policy", "rule", "indexed"], columns="log", values="lower")
        .round(6)
    )
