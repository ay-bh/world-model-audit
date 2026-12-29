"""Compare analytic and sampled scores using the original FetchPush controller."""

import numpy as np
import pandas as pd
from fresh_scene import strategies, STUDY, NPIL, NVAL, NREF, PILOTS
from frontier import joint
from scores import lcb

SEED = 12816931
R = 256


def compute():
    bank = np.load(STUDY / "bank.npz")
    cand = np.load(STUDY / "fixed.npz")["q"][NREF:].reshape(PILOTS, NVAL, 2, 2, 2)
    rows = []
    paired = pd.read_csv(STUDY / "summary.csv")
    for j in range(PILOTS):
        x = bank["x"][j, NPIL:]
        y = bank["obs"][j, NPIL:, 0]
        k = np.load(STUDY / f"check-{j}.npz")["k"][NREF:]
        f = (k > cand[j]).reshape(NVAL, 8).astype(float)
        p = joint(cand[j], strategies(x))
        assert np.max(abs(p.sum(-1) - 1.0)) < 1e-12
        grid = np.arange(NVAL)
        real = f[grid, y]
        exact = lcb(real - (f * p).sum(-1))
        ref = paired.loc[(paired.pilot == j) & (paired.method == "policy"), "direct"].item()
        assert abs(exact - ref) < 1.0e-10
        rng = np.random.default_rng([SEED, j])
        cdf = p.cumsum(-1)
        bounds = []
        for _ in range(R // 16):
            qdraw = np.minimum(7, (rng.random((16, NVAL, 1)) > cdf[None, :, :]).sum(-1))
            bounds.extend(lcb(real[None, :] - f[grid, qdraw]))
        z = np.asarray(bounds)
        rows.append(
            dict(
                pilot=j,
                n=NVAL,
                draw_sets=R,
                analytic=exact,
                draw_mean=z.mean(),
                draw_median=np.median(z),
                draw_sd=z.std(ddof=1),
                exceed05=np.mean(z > 0.05),
            )
        )
    return pd.DataFrame(rows)


if __name__ == "__main__":
    a = compute()
    a.to_csv(STUDY / "classifier.csv", index=False)
    print(a[["analytic", "draw_mean", "draw_sd", "exceed05"]].mean().to_string())
    print("SD over independent pilots", a.draw_mean.std(ddof=1))
