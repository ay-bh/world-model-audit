"""Recompute FetchReach validation and reference estimates from saved arrays."""

from pathlib import Path
from math import log, sqrt
import numpy as np, os

A = Path(__file__).resolve().parents[2] / "results/revision"


def load(n):
    with np.load(A / (n + ".npz"), allow_pickle=False) as archive:
        return {k: archive[k] for k in archive.files}


r, t = load("reference"), load("reference_tree")
q = t["q_path"]
assert len(q) == 32768
following = np.where(t["d"] == r["r"][:, 7], r["r"][:, 8], r["other"])
loss = np.maximum(r["r"][:, 8], r["other"]) - following
print(
    "Independent reference TV, decision loss, follow success (points)",
    100 * (1 - q).mean(),
    100 * loss.mean(),
    100 * following.mean(),
)
assert np.all(loss == 0)
print("Joint-family half width (points)", 100 * sqrt(log(32 / 0.05) / (2 * len(q))))
v, b, o = map(load, ["validation", "blind_tree", "oracle_tree"])
q = b["q_path"]
f = b["event"].astype(float)
pricey = o["true_price"]
diff = f - pricey
n = len(q)
assert n == 262144
miss = (np.mean((1 - q) * (1 - f)), np.mean(pricey - f * q))
tv = np.mean(1 - q)
assert abs(tv - diff.mean() - sum(miss)) < 1e-12
print(
    "Validation TV, event, off-event, impossible, total missed (points)",
    *(100 * z for z in (tv, diff.mean(), *miss, sum(miss))),
)
print(
    "Retrospective bound with determinism only, nominal risk .025",
    100 * (tv - sqrt(log(40.0) / (2 * n))),
)

pilot = load("pilot")["r"]
r = v["r"]
probs = np.empty((n, 4))
for j in range(4):
    for h in range(4):
        a = pilot[pilot[:, j * 2] == h, 2 * j + 1]
        p = np.clip((a.sum() + 0.5) / (len(a) + 1.0), 0.2, 0.8)
        m = r[:, 2 * j] == h
        probs[m, j] = np.where(r[m, 2 * j + 1] > 0, p, 1 - p)
G = probs.prod(axis=1)
norm = probs[:, -1]
s, d = b["s"], b["d"]
F = np.where(s == d, 2.0, 1.0 + np.where(r[:, 8], r[:, 7] == s, r[:, 7] == d) / norm)
k = len(v["bits"])
assert k == 4096
t = np.r_[0, np.exp(np.linspace(np.log(0.2**4), 0.0, k))]
D = load("complete_products")["product"]
assert np.all(v["bits"] == (D > t[:-1]))
rnd = t[np.searchsorted(t, G)]


def edge(x, stakes, alpha, up):
    lam = stakes if not up else -stakes

    lev = np.array([np.log1p(L * x).mean() - log(len(lam) / alpha) / len(x) for L in lam])
    low = 0.0
    high = min(1.0, -0.999999999999 / lam.min()) if up else 1.0
    for _ in range(60):
        m = (low + high) * 0.5
        reject = np.max(lev - np.log1p(lam * m)) > 0
        if reject == up:
            high = m
        else:
            low = m
    return (low + high) / 2 - (0 if up else 1e-7)


pos = np.array([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])
neg = np.array([0.10, 0.25, 0.5, 0.75, 0.95, 0.9999])
for risk in [0.025, 0.05 / 16]:
    print("Risk", risk)
    for kind, x in [("executable", diff), ("unrestricted ordinary test", f - b["worst"])]:
        print(kind, 100 * max(0.0, edge(x, pos, risk, False)))
    for target, W, ct, width, maxW in [
        ("TV", f, b["gamma_price"], 1.0, 1.0),
        ("decision loss", F, 2.0, 2.0, 6.0),
    ]:
        for method in ["bit", "exact"]:
            if method == "bit":
                base = W * G / rnd - ct
                z = np.zeros(k)
                ii = np.flatnonzero((G[:k] <= t[:-1]) & v["bits"])
                z[ii] = k * W[ii] * G[ii] * (1 / t[ii] - 1 / t[ii + 1])
                cap = maxW * (k * max(1 - t[1:-1] / t[2:]) + 1e-9)
            else:
                base = W - ct
                z = W[:k] * np.maximum(1 - G[:k] / D, 0)
                cap = maxW + 1e-9

            L = edge(base, pos / width, risk / 2, False)
            U = edge(z, neg / cap, risk / 2, True)
            B = max(0, L - U)
            if target == "decision loss":
                assert base.mean() < 0 and B == 0
            if target == "TV" and method == "bit":
                assert round(100 * B, 2) == (2.09 if risk == 0.025 else 1.62)
                assert np.count_nonzero(z) == 2
            if target == "TV" and method == "exact":
                assert round(100 * B, 2) == (3.38 if risk == 0.025 else 3.30)
            print(
                target,
                method,
                "base mean, nonzero, correction upper, bound (points)",
                100 * base.mean(),
                np.count_nonzero(z),
                100 * U,
                100 * B,
            )
