"""Compare scores that use the logged probability of the chosen command."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "restarts"))
from fresh_scene import STUDY, strategies, NREF, NVAL, NPIL, PILOTS
from frontier import bit, joint, O, A
from scores import lcb
from scipy.special import expit, logit
from scipy.stats import t
import numpy as np
import pandas as pd

OUT = STUDY.parents[1] / "challenge"
OUT.mkdir(exist_ok=True)


def recode(f, m, d):
    down = np.divide(d, m, out=np.ones_like(m), where=m > 0)
    up = np.divide(1 - d, 1 - m, out=np.ones_like(m), where=m < 1)
    return np.where(m > d, f * down, np.where(m < d, 1.0 - (1.0 - f) * up, f))


def conditional_knapsack(w, v, d):
    # Spend budget d in decreasing order of pilot mass per unit of model mass.
    ratio = np.divide(v, w, out=np.full_like(w, np.inf), where=w > 0)
    order = np.argsort(-ratio, axis=-1, kind="stable")
    mass = np.take_along_axis(w, order, axis=-1)
    free = d[..., None] - (np.cumsum(mass, axis=-1) - mass)
    reward = np.divide(free, mass, out=np.ones_like(w), where=mass > 0).clip(0, 1)
    ans = np.empty_like(w)
    np.put_along_axis(ans, order, reward, axis=-1)
    assert np.max(abs((w * ans).sum(-1) - d)) < 1e-9
    return ans


def check():
    rng = np.random.default_rng(76191)
    for j in [2, 3, 7]:
        n = 10000
        q = rng.dirichlet(np.ones(j), n)
        v = rng.dirichlet(np.ones(j), n)
        f = rng.uniform(size=(n, j))
        f[:500] = 0
        f[500:1000] = 1
        q[1000:1100] = np.eye(j)[0]
        d = rng.random(n)
        d[1100:1200] = 0
        d[1200:1300] = 1
        m = (q * f).sum(-1)
        g = recode(f, m[:, None], d[:, None])
        h = conditional_knapsack(q, v, d)
        assert -1.0e-12 <= g.min() <= g.max() <= 1.0 + 1e-12
        assert np.max(abs((q * g).sum(-1) - d)) < 1e-10
        assert np.min((v * (h - g)).sum(-1)) > -1.0e-10
    print("30,000 conditional budget checks including corner cases")


def rowmethods(q, pilot, pi, gamma):
    f = (pilot > q).astype(float)
    qo = q[:, :, 0, :].sum(-1)
    assert np.min(qo) > 0
    qcond = q / qo[:, :, None, None]
    p = bit(pi)
    b = bit(gamma)
    model = qcond * p[..., None]
    model_gamma = qcond * b[..., None]
    m = (model * f).sum((-1, -2)).clip(0, 1)
    d = (model_gamma * f).sum((-1, -2)).clip(0, 1)
    price = (qo * d).sum(-1)
    g = recode(f, m[:, :, None, None], d[:, :, None, None])
    assert np.max(abs((model * g).sum((-1, -2)) - d)) < 1.0e-10
    v = (pilot * p[..., None]).reshape(len(q), 2, -1)
    h = conditional_knapsack(model.reshape(len(q), 2, -1), v, d)
    assert np.min((v * (h - g.reshape(len(q), 2, -1))).sum(-1)) >= -1.0e-10
    w = np.minimum(1.0, np.divide(b, p, out=np.ones_like(b), where=p > 0))
    ratio = w[:, :, :, None]
    kernels = dict(
        original=f - (1.0 - ratio), clipped=f * ratio, row=g, np=h.reshape(q.shape), known=f
    )
    pr = dict.fromkeys(kernels, price)
    pr["known"] = (qo * m).sum(-1)
    for key, z in kernels.items():
        assert np.max((model * z * qo[:, :, None, None]).sum((1, 2, 3)) - pr[key]) < 1.0e-9
    return {key: z.reshape(len(q), 8) - pr[key][:, None] for key, z in kernels.items()}


def run():
    rows = []
    with np.load(STUDY / "bank.npz") as bank:
        ref = bank["r"]
        xv = bank["x"][:, NPIL:]
        zz = joint(bank["k"], strategies(ref))
        real = bank["obs"][:, NPIL:, 0]
    fixed = np.load(STUDY / "fixed.npz")["q"]
    for j in range(PILOTS):
        q = np.vstack([fixed[:NREF], fixed[NREF + j * NVAL : NREF + (j + 1) * NVAL]])
        pi = strategies(np.vstack([ref, xv[j]]))

        actual = real[j]
        issued = bit(pi[NREF:])[np.arange(NVAL), O[actual], A[actual]]
        observed = np.where(A[actual], issued, 1 - issued)
        reconstructed = np.broadcast_to(observed[:, None], (NVAL, 2))
        check_pi = np.vstack([pi[:NREF], reconstructed])
        v = np.abs(zz - joint(q[:NREF], pi[:NREF])).sum(-1) / 2
        data = np.load(STUDY / f"check-{j}.npz")
        r = data["k"]
        for change in (-1.0, 0.0, 1.0):
            gamma = expit(logit(data["ph"]) + change) if change else data["ph"]
            cases = rowmethods(q, r, pi, gamma)
            masked = rowmethods(q, r, check_pi, gamma)
            for name, mat in cases.items():
                mean = (zz * mat[:NREF]).sum(-1)
                assert np.max(mean - v) < 1e-8
                s = mat[NREF:][np.arange(NVAL), actual]
                if name != "known":
                    err = np.max(abs(masked[name][NREF:][np.arange(NVAL), actual] - s))
                    assert err < 1.0e-10, (name, err)
                L = lcb(s, -2.0 if name == "original" else -1.0)
                rows.append(
                    dict(
                        pilot=j,
                        shift=change,
                        method=name,
                        bank_score=mean.mean(),
                        direct_score=s.mean(),
                        bound=L,
                    )
                )
    df = pd.DataFrame(rows)
    before = pd.read_csv(STUDY / "summary.csv")
    for old, new in [("probability", "original"), ("policy", "known")]:
        assert (
            np.max(
                abs(
                    before.query("method==@old").direct.to_numpy()
                    - df.query("method==@new and shift==0").bound.to_numpy()
                )
            )
            < 1.0e-9
        )
    df.to_csv(OUT / "recoding.csv", index=False)
    print(df.groupby(["shift", "method"])[["bank_score", "bound"]].mean().round(6))
    d = df.query("shift==0").pivot(index="pilot", columns="method", values="bound")
    for a, b in [("row", "original"), ("np", "original"), ("np", "row")]:
        x = d[a] - d[b]
        print(
            a,
            b,
            "mean",
            x.mean(),
            "CI",
            t.interval(0.95, len(x) - 1, loc=x.mean(), scale=x.sem()),
            "wins",
            (x > 0).sum(),
        )
    print("max", d.max())


if __name__ == "__main__":
    check()
    run()
