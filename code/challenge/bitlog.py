"""Compare a threshold that varies by run with fixed bins for action probabilities."""

from offset_eval import *
from scipy.optimize import linprog
from frontier import bit
from scores import LAM
from recoding import conditional_knapsack

BITS = (1, 2, 3, 4, 6, 8)


def knots(n, method):
    if method == "linear":
        return np.linspace(0.0, 1.0, n + 1)
    minimum = 1 / n if method == "universal" else 0.05
    return np.r_[0.0, np.geomspace(minimum, 1.0, n)]


def log_sweep(realized, edges):
    assert (realized > 0).all() and (realized <= 1).all()
    return realized > edges[:-1]


def issued_fees(b, edges, gamma, hit, price, floor):
    n = len(b)
    assert b.dtype == np.bool_ and len(edges) == n + 1
    right = edges[1:]
    left = edges[:-1]
    use = gamma >= floor
    diff = np.maximum(0.0, 1.0 - gamma / right) - np.maximum(
        0.0, 1.0 - gamma / np.where(left > 0.0, left, 1.0e-300)
    )
    cap = np.where(left >= floor, left, floor)
    budget = max(1.0, n * np.maximum(0.0, 1.0 - cap / right).max() + 1.0e-9)
    penalty = np.where(use, n * b * diff, 0.0)
    assert penalty.min() >= -1.0e-11 and penalty.max() <= budget + 1.0e-9
    score = hit * use * (1.0 - penalty) - price
    assert score.min() >= -budget - 1.0e-8 and score.max() <= 1.0 + 1.0e-9
    return score, -budget


def robust_row(q, p, d, l, r):
    n = len(d)
    assert q.shape == (n, 2, 2) and p.shape == q.shape and (q > 0.0).all()
    axes = np.arange(2)[None, :]
    better = (p[:, :, 1] > q[:, :, 1]).astype(int)
    i = np.arange(n)[:, None]
    kink = q[i, axes, better]
    reach = p[i, axes, better]
    zeros = np.zeros(n)
    ones = np.ones(n)

    def candidates():
        yield d, d
        for c in [zeros, kink[:, 0], ones]:
            for t in [zeros, kink[:, 1], ones]:
                yield c, t
            for b in [l, r]:
                yield c, np.divide(d - (1.0 - b) * c, b, out=np.zeros(n), where=b > 0)
        for t in [zeros, kink[:, 1], ones]:
            for b in [l, r]:
                yield np.divide(d - b * t, 1.0 - b, out=np.zeros(n), where=b < 1.0), t

    mid = (l + r) / 2.0
    val = np.full(n, -1.0)
    take = np.zeros((n, 2))
    for a, b in candidates():
        x = a.clip(0, 1)
        y = b.clip(0, 1)
        ok = np.maximum((1.0 - l) * x + l * y, (1.0 - r) * x + r * y) <= d + 1.0e-12
        z = np.stack([x, y], axis=1)
        gains = reach * np.minimum(1.0, z / kink) + (1.0 - reach) * np.maximum(
            0.0, (z - kink) / (1.0 - kink)
        )
        obj = (1.0 - mid) * gains[:, 0] + mid * gains[:, 1]
        ok &= obj > val
        val = np.where(ok, obj, val)
        take = np.where(ok[:, None], z, take)
    g = np.empty_like(q)
    g[i, axes, better] = np.minimum(1.0, take / kink)
    g[i, axes, 1 - better] = np.maximum(0.0, (take - kink) / (1.0 - kink))
    t = (g * q).sum(2)
    assert (
        np.max(np.maximum((1.0 - l) * t[:, 0] + l * t[:, 1], (1.0 - r) * t[:, 0] + r * t[:, 1]) - d)
        < 1.0e-9
    )
    assert np.allclose(val, np.sum(np.stack([1.0 - mid, mid], axis=-1) * (g * p).sum(-1), axis=-1))
    return g, val


def validate():
    rng = np.random.default_rng(78425)
    for n in (2, 10, 130, 1000, 8192):
        for kind in ["universal", "linear", "log"]:
            edges = knots(n, kind)
            for j in range(40):
                z, g = rng.random(2)
                if j < 15:
                    z = rng.choice(edges[1:])
                eps = 1 / n if kind == "universal" else 0.05
                g = max(g, eps)
                B = log_sweep(np.full(n, z), edges)
                s, neg = issued_fees(B, edges, np.full(n, g), np.ones(n), np.zeros(n), eps)
                hit = min(1.0, g / edges[np.searchsorted(edges, z)])
                assert abs(s.mean() - hit) < 1.0e-10 and hit <= min(1.0, g / z) + 1.0e-9
    n = 500
    q = bit(rng.uniform(0.01, 0.99, (n, 2)))
    p = bit(rng.uniform(0, 1, (n, 2)))
    d = np.r_[0.0, 1.0, rng.random(n - 2)]
    l = np.floor(rng.random(n) * 4.0) / 4.0
    r = l + 0.25
    g, value = robust_row(q, p, d, l, r)
    for j in range(n):
        m = (l[j] + r[j]) / 2.0
        cost = -np.r_[(1.0 - m) * p[j, 0], m * p[j, 1]]
        ub = np.array([np.r_[(1.0 - b) * q[j, 0], b * q[j, 1]] for b in (l[j], r[j])])
        s = linprog(cost, A_ub=ub, b_ub=[d[j], d[j]], bounds=(0, 1), method="highs")
        assert s.success and abs(-s.fun - value[j]) < 1.0e-7
    print("600 one-bit identity checks, 500 interval LP checks", flush=True)


def evaluate(d):
    db = np.load(CACHE / "data.npz")
    obs = db["obs"][NP:, 0, d]
    issued = db["prop"][NP:]
    assert len(obs) == NV
    trained = np.load(CACHE / f"pilot-{d}.npz")
    p, q, gamma = (trained[k][NR:] for k in ("p", "q", "gamma"))
    f = (p > q).astype(float)
    i = np.arange(NV)
    o, a, y = O[obs], A[obs], Y[obs]
    hit = f[i, o, a, y]
    base = pd.read_csv(OUT / "offset-scores.csv")
    U = base.loc[base.shift_cm == int(100 * SHIFTS[d]), "C_upper"].iloc[0]

    def rec(kind, s, floor, nbit):
        return dict(
            shift_cm=int(100 * SHIFTS[d]),
            method=kind,
            bits=nbit,
            mean=s.mean(),
            se=s.std(ddof=1) / np.sqrt(len(s)),
            negative_floor=floor,
            low_025=max(0.0, lcb(s, floor, 0.025) - 1.0e-7),
            low_05=max(0.0, lcb(s, floor, 0.05) - 1.0e-7),
            low_40=max(0.0, lcb(s, floor, 0.05 / 40) - 1.0e-7),
            upper_reference=U,
        )

    for kind in ("universal", "linear", "log"):
        gg = gamma if kind == "universal" else gamma.clip(0.05, 0.95)
        lower = 1 / NV if kind == "universal" else 0.05
        proxy = np.where(a, gg[i, o], 1 - gg[i, o])
        price = known_or_clone(q, f, gg)
        edges = knots(NV, kind)
        message = log_sweep(issued, edges)
        s, floor = issued_fees(message, edges, proxy, hit, price, lower)
        yield rec(kind, s, floor, 1)
        if kind == "log":
            yield rec("clipped_floor", hit * np.minimum(1.0, proxy / issued) - price, -1.0, -1)
    price = known_or_clone(q, f, gamma)
    ro = q[i, o]
    wo = ro[:, 0, :].sum(-1)
    qcond = ro / wo[:, None, None]
    pcond = p[i, o] / p[i, o, 0, :].sum(-1)[:, None, None]
    price_o = (bit(gamma[i, o]) * (qcond * f[i, o]).sum(-1)).sum(1)
    actual_row = np.where(a, issued, 1.0 - issued)
    for k in BITS:
        code = np.floor(actual_row * 2**k).astype(int).clip(0, 2**k - 1)
        g, _ = robust_row(qcond, pcond, price_o, code / 2**k, (code + 1.0) / 2**k)
        yield rec("fixed_bins", g[i, a, y] - price, -1.0, k)


if __name__ == "__main__":
    validate()
    d = pd.DataFrame([row for shift in range(2) for row in evaluate(shift)])
    d.to_csv(OUT / "bit-comparison.csv", index=False)
    print(d.round(6).to_string(index=False))
