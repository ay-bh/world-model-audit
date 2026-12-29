"""Explore alternative controller fits and estimate decision loss in FetchPush."""

from single_eval import (
    SRC,
    BASE,
    CACHE,
    NP,
    NV,
    NR,
    DAYS,
    lcb,
    issued_fees,
    knots,
    candidate,
    strategies,
)
from scipy.stats import beta
import numpy as np, pandas as pd

BUDGETS = (128, 256, 512, 1024, 2048, 4096, 16384, 65536, 262144)
HALF_WIDTH = 0.01


def policy_rows(t):
    return np.stack([1.0 - t, t], axis=-1)


def fitted_rules(x, records, n):
    v = (x - np.array([0.110, 0.0, 0.115])) / np.array([0.009, 0.012, 0.02])
    X = np.column_stack([np.ones(n), v[:n], records[:n, 0]])
    coef = np.linalg.lstsq(X, records[:n, 1], rcond=None)[0]
    print("linear coefficients", coef)
    phat = np.column_stack([np.ones(len(x) - n), v[n:]]) @ coef[:-1]
    ols = (phat[:, None] + np.arange(2) * coef[-1]).clip(0.00001, 0.99999)
    simple = np.stack([records[:n, 1][records[:n, 0] == i].mean() for i in (0, 1)])
    return ols, np.broadcast_to(simple, ols.shape)


def scaled_band(q, ev, rule, o, a, y, flags, width):
    i = np.arange(len(q))
    weight = q[:, :, 0, :].sum(-1)
    conditional = q / weight[:, :, None, None]
    c = (conditional * ev).sum(-1)
    target = (c * policy_rows(rule)).sum(-1)
    price = (weight * target).sum(-1)
    theta = rule[i, o]
    low = np.where(flags, 0.0, np.maximum(0.0, theta - width))
    high = np.where(flags, 1.0, np.minimum(1.0, theta + width))
    at_low = (c[i, o] * policy_rows(low)).sum(-1)
    at_high = (c[i, o] * policy_rows(high)).sum(-1)
    worst = np.maximum(at_low, at_high)
    shrink = np.minimum(1.0, np.divide(target[i, o], worst, out=np.ones(len(q)), where=worst > 0))
    assert np.max(shrink * worst - target[i, o]) <= 1.0e-12
    return ev[i, o, a, y] * shrink - price


def cp(exceptions, k, risk):
    return 1.0 if exceptions == k else float(beta.ppf(1 - risk, exceptions + 1, k - exceptions))


def exploratory():
    data = np.load(SRC / "ordinary.npz")
    x = data["x"]
    rec = data["records"].astype(int)
    o, a = rec[NP:, :2].T
    i = np.arange(NV)
    theta = np.load(SRC / "comparators.npz")["prob1"]
    assert np.array_equal(theta > 0.5, o == 0)
    ols, coarse = fitted_rules(x, rec, NP)
    q = np.load(CACHE / "single-model.npy")
    all_rows, partial = [], []
    for d, cm in enumerate(DAYS):
        y = rec[NP:, d + 2]
        pilot = np.load(CACHE / f"single-fit-{d}.npz")
        ev = (pilot["p"] > q).astype(float)
        for key, rule in [("neural", pilot["gamma"]), ("linear", ols), ("coarse", coarse)]:
            price = (ev * q * policy_rows(rule)[:, :, :, None]).sum((1, 2, 3))
            g = rule[i, o]
            guessed = np.where(a, g, 1.0 - g)
            score, floor = issued_fees(
                data["bit"], knots(NV, "universal"), guessed, ev[i, o, a, y], price, 1.0 / NV
            )

            def keep(method, s, b=-1.0, flags=None):
                all_rows.append(
                    dict(
                        shift_cm=cm,
                        rule=key,
                        method=method,
                        mean=s.mean(),
                        lower=max(0.0, lcb(s, b, 0.025) - 1.0e-7),
                        flags=-1 if flags is None else int(flags.sum()),
                    )
                )

            keep("scheduled", score, floor)
            if key == "neural":
                assert np.allclose(score, pilot["s"], rtol=0, atol=2e-9)

            flags = np.abs(g - theta) > HALF_WIDTH
            fixed = scaled_band(q, ev, rule, o, a, y, flags, HALF_WIDTH)
            keep("fixed-band", fixed, -1.0, flags)
            ordinary = scaled_band(q, ev, rule, o, a, y, np.zeros_like(flags), HALF_WIDTH)
            assert (ordinary <= fixed + flags + 1.0e-10).all()
            naive = lcb(ordinary, -1.0, 0.0125)
            for k in BUDGETS:
                count = int(flags[:k].sum())
                u = cp(count, k, 0.0125)
                partial.append(
                    dict(
                        shift_cm=cm,
                        rule=key,
                        n=len(o),
                        k=k,
                        count=count,
                        flag_upper=u,
                        base=naive,
                        lower=max(0.0, naive - u - 1.0e-7),
                    )
                )
    a = pd.DataFrame(all_rows)
    b = pd.DataFrame(partial)
    a.to_csv(BASE / "alternative-pilots.csv", index=False)
    b.to_csv(BASE / "partial-pilot.csv", index=False)
    print(a.round(6).to_string(index=False))
    print(b[(b.rule == "linear") & (b.shift_cm == -4)].round(6).to_string(index=False))


def decisions():
    test = np.load(SRC / "reference.npz")
    x = test["x"]
    reports = test["law"][:, :, 0, 0]
    assert np.array_equal(reports, test["law"][:, :, 1, 0])
    q = candidate(x)[:, :, :, 1]
    policy = policy_rows(strategies(x))
    model = (q * policy).sum((1, 2))
    action = q.argmax(-1)
    rows = []
    for j, cm in enumerate(DAYS):
        responses = test["law"][:, :, :, 1 + j]

        env = np.stack(
            [(responses * (reports == obs)[:, :, None]).mean(1) for obs in (0, 1)], axis=1
        )
        actual = (policy * env).sum((1, 2))
        chosen = np.take_along_axis(env, action[:, :, None], axis=-1).sum((1, 2))
        optimal = env.max(-1).sum(1)
        loss = optimal - chosen
        assert (loss >= -1.0e-15).all() and (loss <= 1 + 1.0e-15).all()
        rows.append(
            dict(
                shift_cm=cm,
                n=NR,
                predicted=model.mean(),
                actual=actual.mean(),
                discrepancy=(actual - model).mean(),
                model_greedy=chosen.mean(),
                oracle=optimal.mean(),
                regret=loss.mean(),
                se=loss.std(ddof=1) / np.sqrt(NR),
            )
        )
    z = pd.DataFrame(rows)
    print(z.round(6).to_string(index=False))
    z.to_csv(BASE / "decision-loss.csv", index=False)


if __name__ == "__main__":
    decisions()
    exploratory()
