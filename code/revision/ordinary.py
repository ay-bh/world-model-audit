"""Bound CartPole errors from ordinary logs given the inputs to the controller."""

import numpy as np
from scipy.special import betaincinv
from math import log, sqrt

GRID = (1, 8, 32, 128, 512, 2048)
SLOPES = (0, 0.25, 1, 4, 16, 64, 256)
GUARD = 1.0e-9


def group_lower(success, total, tail):
    pos = success > 0
    ans = np.zeros_like(total, dtype=float)
    ans[pos] = betaincinv(success[pos], 1 + total[pos] - success[pos], tail)
    return np.maximum(0.0, ans - 1.0e-12)


def get_rows(key, action, size, tail):
    m = np.bincount(key, minlength=size)
    t = np.bincount(key[action == 1], minlength=size)
    return group_lower(t, m, tail), 1 - group_lower(m - t, m, tail)


def mix_max(v0, v1, lo, hi):
    return v0 + (v1 - v0) * np.where(v1 > v0, hi, lo)


def indexed(x):
    return np.floor((x + 0.06) / 0.12 * 64).astype(int).clip(0, 63)


def structured_tv(x, r, p, q, alpha):
    h, a, o, b, y = r.astype(int).T
    n = len(x)

    # Reserve half the risk for two tails on each of the six policy rows.
    tail = alpha / (2 * 12)
    l1, u1 = get_rows(2 * (x >= 0).astype(int) + h, a, 4, tail)
    l2, u2 = get_rows(o, b, 2, tail)

    weighed = ((p > q) * q).reshape(64, 2, 2, 2, 2, 2).sum(-1)
    first = mix_max(weighed[..., 0], weighed[..., 1], l2, u2).sum(-1)
    keys = 2 * (np.arange(64)[:, None] >= 32).astype(int) + np.arange(2)
    model = mix_max(first[..., 0], first[..., 1], l1[keys], u1[keys]).sum(-1)
    assert np.min(model) >= 0 and np.max(model) < 1 + 1.0e-10
    bins = indexed(x)
    path = 16 * h + 8 * a + 4 * o + 2 * b + y
    realized = np.mean((p > q)[bins, path])
    price = np.mean(model[bins])
    margin = sqrt(2 * log(2 / alpha) / n)
    return dict(
        tv_known_inputs=max(0.0, realized - price - margin - GUARD),
        event_frequency=realized,
        price_upper=price,
        tv_margin=margin,
    )


def data_groups(x, r, p, q):
    h, a, o, b, y = r.astype(int).T
    bins = indexed(x)
    prefix = 4 * h + 2 * a + o

    d = q.reshape(64, 8, 2, 2)[:, :, :, 1].argmax(-1)[bins, prefix]
    s = p.reshape(64, 8, 2, 2)[:, :, :, 1].argmax(-1)[bins, prefix]
    keep = s != d
    return (
        len(x),
        ((x[keep] + 0.06) / 0.12).clip(0, 1),
        prefix[keep],
        s[keep],
        (b[keep] == s[keep]).astype(int),
        y[keep],
    )


def stratified(groups, alpha, bins=None, classes=2):
    n, z, prefix, s, arm, y = groups
    if bins is None:
        # This grouping assumes the last action depends only on the last report.
        group = 2 * (prefix % classes) + s
        J = 2 * classes
    else:
        bucket = np.minimum(bins - 1, (z * bins).astype(int))
        group = (2 * prefix + s) * bins + bucket
        J = 16 * bins
    j = 2 * group + arm
    m = np.bincount(j, minlength=2 * J).reshape(J, 2)
    l = np.bincount(j, weights=y, minlength=2 * J).reshape(J, 2)
    keep = m.min(1) > 0
    m, l = m[keep], l[keep]
    w = m.sum(1) / n
    observed = l[:, 1] / m[:, 1] - l[:, 0] / m[:, 0]
    diffscale = w**2 * (1 / m[:, 0] + 1 / m[:, 1])
    rho = alpha / (2 if bins is None else 3)
    pop = sqrt(log(1 / rho) / (2 * n))
    if bins is not None:
        total = m.sum(1)
        # Correct for all J groups, including those dropped for a missing arm.
        low = group_lower(m[:, 1], total, rho / (2 * J))
        high = 1 - group_lower(m[:, 0], total, rho / (2 * J))
        denom = 4 * np.minimum(low * (1 - low), high * (1 - high))
    rows = []
    for slope in SLOPES if bins is not None else (0,):
        if slope == 0:
            bias = np.zeros_like(w)
        else:
            bias = np.divide(
                min(slope / bins, 1.0), denom, where=denom > 0, out=np.full_like(w, np.inf)
            )
        use = bias < 1.0
        eff = float(w[use].sum())
        within = sqrt(log(1 / rho) * 0.5 * float(diffscale[use].sum()))
        raw = float(np.sum(w[use] * observed[use]))
        penalty = float(np.sum(w[use] * bias[use]))
        rows.append(
            dict(
                bins=(bins or 0),
                slope=slope,
                mass=eff,
                raw=raw,
                bias=penalty,
                success_margin=within,
                pop_margin=pop,
                bound=max(0.0, raw - penalty - within - pop - GUARD),
            )
        )
    return rows


def compare(x, r, p, q, alpha):
    groups = data_groups(x, r, p, q)
    report = stratified(groups, alpha)[0]
    details = [v for b in GRID for v in stratified(groups, alpha / len(GRID), b)]
    best = {f"L{L}": max(v["bound"] for v in details if v["slope"] == L) for L in SLOPES}
    return dict(
        decision_report=report["bound"],
        obs_contrast=report["raw"],
        disagreement=len(groups[1]) / len(x),
        **structured_tv(x, r, p, q, alpha),
        **best,
    ), [report, *details]
