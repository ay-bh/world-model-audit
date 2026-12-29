"""Explore schedules for inspecting only a subset of FetchPush runs."""

from pilot_check import fitted_rules, BUDGETS, policy_rows
from single_eval import SRC, BASE, CACHE, NP, NV, DAYS, lcb
import numpy as np
import pandas as pd


def schedule(k, style):
    t = np.linspace(0.0, 1.0, k + 1)
    if style == "shifted":
        t = 0.01 * np.expm1(np.log(101.0) * t)
        t[-1] = 1.0
    return t


def upper(z, b, risk):
    assert np.min(z) >= -1.0e-10 and z.max() <= b + 1.0e-9 and b > 0
    stakes = np.array([0.1, 0.25, 0.5, 0.75, 0.95, 0.9999]) / b
    return min(
        b,
        min(
            -np.expm1((np.log(risk / len(stakes)) + np.log1p(-u * z).sum()) / len(z)) / u
            for u in stakes
        ),
    )


def scores(t, flags, g, hits, price, min_g):
    k = len(t) - 1
    assert len(flags) == k and (g >= min_g).all() and (g > 0).all()
    end = t[np.searchsorted(t, g, side="left")]
    base = hits * (g / end) - price
    left, right = t[:-1], t[1:]
    active = (left >= g[:k]) & flags
    debit = np.zeros(k)
    debit[active] = k * hits[:k][active] * g[:k][active] * (1 / left[active] - 1 / right[active])

    # The floor must be fixed before validation. Using the sample minimum breaks the bound.
    possible = left >= min_g
    possible[0] = False
    B = 1.0e-10 + k * np.max(1.0 - left[possible] / right[possible], initial=0.0)
    assert np.max(debit) < B + 1.0e-10
    return base, debit, B


def endpoints(base, debit, B, risk):
    L = lcb(base, -1.0, risk / 2.0)
    U = upper(debit, B, risk / 2.0)
    return L, U, max(0.0, L - U - 1.0e-7)


def explore():
    data = np.load(SRC / "ordinary.npz")
    x = data["x"]
    rec = data["records"].astype(int)
    o, a = rec[NP:, :2].T
    i = np.arange(NV)
    issued = np.load(SRC / "comparators.npz")["issued"]
    linear, coarse = fitted_rules(x, rec, NP)
    q = np.load(CACHE / "single-model.npy")
    results = []
    for d, cm in enumerate(DAYS):
        y = rec[NP:, d + 2]
        pilot = np.load(CACHE / f"single-fit-{d}.npz")
        ev = (pilot["p"] > q).astype(float)
        hits = ev[i, o, a, y]
        for name, r in [("neural", pilot["gamma"]), ("linear", linear), ("coarse", coarse)]:
            rule = r.clip(0.05, 0.95)
            g = np.where(a, rule[i, o], 1.0 - rule[i, o])
            price = (ev * q * policy_rows(rule)[:, :, :, None]).sum((1, 2, 3))
            for style in ("uniform", "shifted"):
                for k in BUDGETS:
                    t = schedule(k, style)
                    B = issued[:k] > t[:-1]
                    u, v, lim = scores(t, B, g, hits, price, 0.05)
                    l, pen, z = endpoints(u, v, lim, 0.025)
                    results.append(
                        dict(
                            shift_cm=cm,
                            rule=name,
                            scheme=style,
                            k=k,
                            base=u.mean(),
                            debit=v.mean(),
                            max_charge=lim,
                            ordinary=l,
                            margin=pen,
                            lower=z,
                        )
                    )
    df = pd.DataFrame(results)
    df.to_csv(BASE / "sparse.csv", index=False)
    for d in (0, -3, -4):
        print(
            d,
            df.loc[df.shift_cm == d]
            .pivot(index="k", columns=["rule", "scheme"], values="lower")
            .round(5),
        )


if __name__ == "__main__":
    explore()
