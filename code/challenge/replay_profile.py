"""Check the replay bound across possible first-response probabilities."""

from replay_bound import *

SIDE = 8
GRIDQ = (np.arange(SIDE + 1) / SIDE).astype(float)
CART = np.array(list(product(GRIDQ, repeat=A)))
LOSS = 0.5 / SIDE**2


def scoremat(x, ep, pick):
    a = x[:, 0] // 2
    y = x[:, 0] % 2
    code = (x[:, 1:] // 2) @ (A ** np.arange(J - 2, -1, -1))
    d = pick[a, 1, code].astype(float) - pick[a, 0, code].astype(float)
    c = np.bincount(ep)
    base = np.bincount(ep, weights=(d + 1.0) * y) / c
    coef = np.zeros((len(c), A))
    prob = np.zeros_like(coef)
    np.add.at(coef, (ep, a), d + 1.0 + 2 * y)
    np.add.at(prob, (ep, a), 1.0)
    prob /= c[:, None]
    coef /= c[:, None]

    def evaluate(theta):
        return base + 2 * (theta * theta) @ prob.T - theta @ coef.T

    return evaluate


def one(task, source):
    tr, _, _, wtr = split(task, "train", source)
    x, ids, ep, wt = split(task, "test", source)
    u, b = partial(tr, wtr, J - 1)
    pick = u > b
    z, adj = partial(x, wt, J - 1)
    event = (z - adj)[pick].sum()
    evals = scoremat(x, ep, pick)
    s = evals(CART) - LOSS
    radius = 0.5 + LOSS
    assert s.min() >= -radius - 1.0e-10

    logs = np.column_stack([np.log1p(lam * s / radius).sum(-1) for lam in GRID])
    row = dict(
        task=task, split=source, n=len(ids), held=event, radius=radius, minimum=s.mean(1).min()
    )
    assert row["minimum"] <= event + 1.0e-8
    for name in ("fixed", "adapted"):
        for family in (1, 18, 54):
            l, z = lower(logs, len(ids), radius, 0.05 / family, name == "fixed")
            row[name + str(family)] = l
            row[name + "_log10"] = z
    return row


def check():
    g = np.random.default_rng(717212)
    for _ in range(200):
        z = g.dirichlet(np.ones(3 * A * 2)).reshape(A, 2, 3)
        d = np.array([-1.0, 0.0, 1.0])
        y = np.array([0.0, 1.0])
        theta = z[:, 1].sum(1) / z.sum((1, 2))

        def val(b):
            return np.sum((y - b[:, None])[:, :, None] * (1 + d - 2 * b[:, None])[:, None, :] * z)

        null = z.sum(2)[:, :, None] * z.sum(1)[:, None, :] / z.sum((1, 2))[:, None, None]
        assert abs(val(theta) - ((z - null)[:, 1, :] * d).sum()) < 1.0e-11
        a = theta * SIDE
        l = np.floor(a)
        t = a - l
        avg = sum(np.prod(np.where(v > 0, t, 1.0 - t)) * val((l + v) / SIDE) for v in VERTICES)
        assert val(theta) - 1.0e-12 <= avg <= val(theta) + LOSS + 1.0e-12


if __name__ == "__main__":
    check()
    t = pd.DataFrame([one(task, src) for task in TASKS for src in ("hash", "ordered")])
    t.to_csv(OUT / "replay-profile.csv", index=False)
    print(
        t[
            [
                "task",
                "split",
                "n",
                "held",
                "minimum",
                "fixed1",
                "fixed18",
                "fixed54",
                "adapted1",
                "adapted54",
            ]
        ]
        .round(4)
        .to_string(index=False)
    )
