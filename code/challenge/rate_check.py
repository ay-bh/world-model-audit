"""Check how the confidence method affects bounds at each inspection budget."""

from pathlib import Path
import numpy as np
import pandas as pd
from sparse import scores, policy_rows
from only_budget import grid, TRAIN, N, K, net

OUT = Path(__file__).resolve().parents[2] / "results" / "challenge"


def check(p):
    folder = OUT / "budget" / f"isolated-{p}"
    df = pd.read_csv(folder / "budget.csv")
    m = np.load(folder / "budget-model.npz")
    q = m["q"]
    data = np.load(folder / "ordinary.npz")
    val = data["records"][TRAIN:].astype(int)
    o, a = val[:, :2].T
    i = np.arange(N)
    result = []
    for d, cm in enumerate([0, -3, -4]):
        y = val[:, 2 + d]
        fit = np.load(folder / f"budget-fit-{d}.npz")
        e = fit["p"] > q
        hit = e[i, o, a, y]
        for name in ["linear", "interaction", "neural"]:
            g = (fit["gamma"] if name == "neural" else m[name]).clip(0.05, 0.95)
            prob = np.where(a, g[i, o], 1.0 - g[i, o])
            price = (e * q * policy_rows(g)[:, :, :, None]).sum((1, 2, 3))
            for k in (256, 512, 1024, 2048, 4096):
                step = K // k
                marked = np.arange(0, K, step)
                order = np.r_[marked, np.setdiff1d(i, marked, assume_unique=True)]
                x, z, b = scores(
                    grid()[::step], data["bit"][::step], prob[order], hit[order], price[order], 0.05
                )
                b += 9.0e-10
                assert x.min() >= -1 - 1.0e-9 and x.max() <= 1 + 1.0e-9

                asym = max(np.expm1(np.log1p(x * t).mean()) / t for t in net.STAKES)
                gap = x.mean() - asym
                assert gap >= -1.0e-10
                sub = df.loc[(df.k == k) & (df.rule == name) & (df.shift_cm == cm)]
                assert len(sub) == 2
                for r in sub.itertuples():
                    assert (
                        abs(x.mean() - r.base_mean) < 1.0e-9
                        and abs(z.mean() - r.debit_mean) < 1.0e-9
                    )
                    risk = r.risk / 2
                    lower = x.mean() - np.sqrt(2 * np.log(1 / risk) / N)
                    half = -2 * b * np.expm1((np.log(risk) + np.log1p(-z / (2 * b)).sum()) / k)
                    assert abs(b - r.range_limit) < 1.0e-9 and half >= 0.0
                    result.append(
                        dict(
                            policy=p,
                            shift_cm=cm,
                            rule=name,
                            k=k,
                            risk=r.risk,
                            original=r.lower,
                            jensen=gap,
                            hoeffding=lower,
                            half=half,
                            hybrid=max(0.0, lower - r.penalty - 1.0e-7),
                            simple=max(0.0, lower - half - 1.0e-7),
                        )
                    )
    return result


if __name__ == "__main__":
    ans = pd.DataFrame(check(0) + check(1))
    assert len(ans) == 180
    ans.to_csv(OUT / "rate-check.csv", index=False)
    print(ans.loc[(ans.risk == 0.025) & (ans.k == 4096)].round(6).to_string(index=False))
