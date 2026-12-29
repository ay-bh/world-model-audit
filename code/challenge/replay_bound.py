"""Bound replay discrepancy using the first robot response and subsequent commands."""

from archives import *
from feedback import partial
from sensitivity import split
from scipy.special import logsumexp
from itertools import product

GRID = np.array([0.03, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.75, 0.85, 0.95])
VERTICES = np.array(list(product((0.0, 1.0), repeat=A)))


def replay_scores(x, w, e, pick, b):
    a = x[:, 0] // 2
    y = x[:, 0] % 2
    code = (x[:, 1:] // 2) @ (A ** np.arange(J - 2, -1, -1))
    d = pick[a, 1, code].astype(float) - pick[a, 0, code].astype(float)
    c = np.bincount(e)
    obs = np.bincount(e, weights=(d - b[a]) * y) / c
    coeff = np.zeros((len(c), A))
    np.add.at(coeff, (e, a), d - b[a])
    matrix = obs[None, :] - VERTICES @ (coeff / c[:, None]).T
    assert matrix.shape == (16, len(c))
    theta = np.divide(
        np.bincount(a, weights=w * y, minlength=A),
        np.bincount(a, weights=w, minlength=A),
        out=np.zeros(A),
        where=np.bincount(a, weights=w, minlength=A) > 0,
    )
    observed = (obs - (coeff / c[:, None]) @ theta).mean()
    return matrix, observed


def log_evalue(scores, radius):
    return np.log1p(GRID[None, :, None] * scores[:, None, :] / radius).sum(2)


def lower(logs, n, radius, alpha, independent):
    def logm(r):
        arr = logs - n * np.log1p(GRID * r / radius)
        if independent:
            return logsumexp(arr.min(0)) - np.log(len(GRID))
        return logsumexp(arr, axis=1).min() - np.log(len(GRID) * len(arr))

    lo, hi = 0.0, 1.0
    for i in range(52):
        mid = (lo + hi) / 2
        if logm(mid) >= -np.log(alpha):
            lo = mid
        else:
            hi = mid
    return lo, logm(0.0) / np.log(10)


def study(task, splitname):
    tr, _, _, wtr = split(task, "train", splitname)
    x, ids, ep, wt = split(task, "test", splitname)
    train, base = partial(tr, wtr, J - 1)
    pick = train > base
    den = train.sum((1, 2))
    diff = pick[:, 1].astype(float) - pick[:, 0].astype(float)
    means = (diff * train.sum(1)).sum(1)
    anchors = np.divide(means, den, out=np.zeros(A), where=den > 0)
    z, adj = partial(x, wt, J - 1)
    event = (z - adj)[pick].sum()
    for variant, b in [("baseline", np.zeros(A)), ("centered", anchors)]:
        s, value = replay_scores(x, wt, ep, pick, b)
        assert abs(event - value) < 1e-9
        rad = 1 + max(abs(b))
        assert np.max(abs(s)) <= rad + 1.0e-9
        logs = log_evalue(s, rad)
        row = dict(
            task=task,
            split=splitname,
            method=variant,
            held=event,
            n=len(ids),
            radius=rad,
            minimum=s.mean(1).min(),
        )
        for regime in ("fixed", "adapted"):
            for multiple in [1, 9, 36]:
                l, p = lower(logs, len(ids), rad, 0.05 / multiple, regime == "fixed")
                row[regime + str(multiple)] = l
                row[regime + "_log10"] = p
        yield row


if __name__ == "__main__":
    rows = pd.DataFrame(
        [d for task in TASKS for src in ("hash", "ordered") for d in study(task, src)]
    )
    rows.to_csv(OUT / "replay-bound.csv", index=False)
    show = [
        "held",
        "radius",
        "minimum",
        "fixed1",
        "fixed36",
        "adapted1",
        "adapted36",
        "fixed_log10",
    ]
    print(rows.groupby(["split", "method"])[show].median().round(5).to_string())
    print(rows.query("method=='centered'").set_index(["split", "task"])[show].round(5).to_string())
