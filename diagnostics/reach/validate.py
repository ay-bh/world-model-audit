"""Verify event prices and bounds for the retrospective FetchReach audit."""

from pathlib import Path
from itertools import product
import numpy as np, math, csv, sys
from scipy.optimize import brentq
from scipy.special import expit, softmax

D = Path(__file__).resolve().parent


def read(path):
    with np.load(path) as f:
        return {k: f[k] for k in f.files}


def toy():
    rng = np.random.default_rng(20261222)
    path = np.array(list(product(range(2), repeat=4)))
    signs = np.array(list(product(range(2), repeat=3)))
    mask = np.array([(path[:, 0] == s[0]) & (path[:, 2] == s[1 + path[:, 1]]) for s in signs])
    worst = -1.0
    count = 0
    for _ in range(64):
        q = rng.dirichlet([1, 1], 2)
        w = rng.dirichlet([1, 1], (2, 2, 2))
        a, x, b, y = path.T
        mass = q[a, x] * w[a, x, b, y]
        qm = mask * mass
        assert np.allclose(qm.sum(1), 1.0, atol=1.0e-14, rtol=0.0)

        for j in range(0, 65536, 4096):
            event = ((np.arange(j, j + 4096)[:, None] >> np.arange(16)) & 1).astype(float)
            e = event @ qm.T
            price = np.column_stack(
                [np.maximum(e[:, sel[0]], e[:, sel[1]]) for sel in (np.where(u)[0] for u in mask.T)]
            )
            g = event - price
            for sel, law in zip(mask, qm):
                gsub = g[:, sel]
                mt = np.max(gsub, axis=1)
                lhs = np.maximum(gsub, mt[:, None] - 1) @ law[sel]
                worst = max(worst, float(lhs.max()))
                assert lhs.max() < 3.0e-14
            count += len(event) * len(mask)
    print(
        "Exhaustive binary events at 64 small models, event-policy checks",
        count,
        "maximum B.2 lhs",
        worst,
    )


def leafvalues(m, x, path):
    m = {k: v.astype(float) for k, v in m.items()}
    h = np.tanh(m["state.weight"] @ (x / 0.15) + m["state.bias"])
    p = np.ones(len(path))
    for t in range(4):
        i = (
            m["gru.weight_ih"][:, path[:, 2 * t]].T
            + m["gru.weight_ih"][:, 4 + path[:, 2 * t + 1]].T
            + m["gru.bias_ih"]
        )
        v = h @ m["gru.weight_hh"].T + m["gru.bias_hh"]
        a, b, c = np.split(i, 3, axis=-1)
        d, e, f = np.split(v, 3, axis=-1)
        z = expit(b + e)
        h = z * h + (1 - z) * np.tanh(c + expit(a + d) * f)
        if t < 3:
            nxt = softmax(h @ m["next.weight"].T + m["next.bias"], axis=1)
            p *= nxt[np.arange(len(p)), path[:, 2 * t + 2]]
    s = expit((h @ m["success.weight"].T + m["success.bias"])[:, 0])
    return p * np.where(path[:, -1], s, 1 - s)


def auxprice(w, r, step=0, onpath=True):
    branches = np.split(w, 2)
    commands = [int(r[2 * step + 1])] if onpath else [0, 1]
    if step == 3:
        return max(float(sum(branches[i])) for i in commands)
    return max(
        math.fsum(
            auxprice(z, r, step + 1, onpath and j == r[2 * step + 2])
            for j, z in enumerate(np.split(branches[i], 4))
        )
        for i in commands
    )


def cert(g, alpha):
    sts = [0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95]
    roots = []
    for stake in sts:
        rhs = (np.log1p(g * stake).sum(dtype=np.longdouble) + math.log(alpha / len(sts))) / len(g)
        roots.append(brentq(lambda u: math.log1p(u * stake) - rhs, -1, 1, xtol=1.0e-14))
    return max(roots) - 1.0e-7


def compare(original):
    new = read(D / "outputs/details.npz")
    old = read(original / "blind_tree.npz")
    assert len(new["q"]) == 262144
    for s, t in [("q", "q_path"), ("hit", "event"), ("free", "worst")]:
        x = max(abs(new[s] - old[t]))
        assert x < 1e-11, (s, x)
        print("All-row", s, "max difference from original audit", x)
    print("Rows with strictly lower price", np.count_nonzero(new["free"] - new["forced"] > 1e-12))
    x, r = map(read(D / "inputs/records.npz").get, ("x", "r"))
    q, p = [read(D / f"inputs/{k}_weights.npz") for k in ("candidate", "pilot")]
    maxdiff = 0.0
    for i in np.linspace(0, len(r) - 1, 32, dtype=int):
        path = np.array(
            list(
                product(
                    [r[i, 0]],
                    range(2),
                    range(4),
                    range(2),
                    range(4),
                    range(2),
                    range(4),
                    range(2),
                    range(2),
                )
            )
        )
        qw = leafvalues(q, x[i], path)
        pw = leafvalues(p, x[i], path)
        w = qw * (pw > qw)
        for key, onpath in [("free", False), ("forced", True)]:
            d = abs(auxprice(w, r[i], 0, onpath) - new[key][i])
            maxdiff = max(maxdiff, d)
            assert d < 1e-10, (key, d)
    print(
        "Separate GRU and recursive backup on all 2048 leaves at 32 starts, max discrepancy",
        maxdiff,
    )
    with (D / "outputs/bounds.csv").open() as f:
        for row in csv.DictReader(f):
            k = "free" if row["price"] == "unrestricted maximum" else "forced"
            g = new["hit"] - new[k]
            v = cert(g, float(row["risk"]))
            assert abs(v - float(row["unclipped"])) < 1e-11
            print("Independent interval inversion", row["price"], row["risk"], v)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        compare(Path(sys.argv[1]).resolve())
    else:
        toy()
