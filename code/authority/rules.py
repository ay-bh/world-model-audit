"""Use the pilot to rank each observed response among model draws."""

import numpy as np
from scipy.special import ndtri, ndtr, gammaincc
from history_tree import H, J, A, K, histories, joint, suffix

TEMPS = 2.0 ** np.arange(-3, 4)
SYN = 8192


def draw(r, s, mu, m, rng, n=SYN):
    path = rng.choice(K**J, n, p=joint(r, mu))
    tape = (path[:, None] // (K ** np.arange(J - 1, -1, -1))) % K
    h, y, _ = histories(tape)
    z = rng.binomial(m, s[h])
    return h, y, z, rng.random(n)


def slots(score, h, y, z, m):
    b = z + y
    n = np.where(y, b, m + 1 - b)
    d = np.where(y, -1.0, 1.0) * score[h]
    before = np.where((d > 0) | ((d == 0) & (y == 1)), m + 1 - n, 0)
    return n, d, before


def variants(r, s, mu, h, y, z, u, m, rng, depth):
    odds = np.log(r) - np.log1p(-r) - np.log(s) + np.log1p(-s)
    k = m + 1
    n, d, a = slots(odds, h, y, z, m)
    local = (a + n * rng.random(y.shape)) / k
    yield "stouffer", ndtr(ndtri(local).sum(1) / np.sqrt(J))
    yield "fisher", gammaincc(J, -np.log(local).sum(1))
    v = u.copy()
    for j in reversed(range(J)):
        v = (a[:, j] + n[:, j] * v) / k
    yield "current", v
    sh, sy, sz, su = draw(r, s, mu, m, rng)
    sn, sd, sa = slots(odds, sh, sy, sz, m)
    count, delta, shift = [np.concatenate([sv, v]) for sv, v in zip((sn, sd, sa), (n, d, a))]
    branch = 2 * suffix(depth)[np.concatenate([sh, h])] + np.concatenate([sy, y])
    for kind in ("normal", "specific"):
        v = np.r_[su, u]
        for j in reversed(range(J)):
            num, other, off = count[:, j], delta[:, j], shift[:, j]
            if j == J - 1:
                v = (off + num * v) / k
                continue
            t = ndtri(v)
            train = -ndtri(np.clip(v[:SYN], 1.0e-12, 1 - 1.0e-12))
            scale = max(0.0, train.mean())
            if kind == "normal":
                v = (
                    (off + num * v) / k
                    if scale == 0
                    else (num * v + (k - num) * ndtr(t + other / scale)) / k
                )
            else:
                labels = branch[:, j]
                rows = labels[:SYN]
                cap = int(labels.max()) + 2
                mu0 = (np.bincount(rows, train, minlength=cap) + 32 * scale) / (
                    np.bincount(rows, minlength=cap) + 32.0
                )
                sigma = np.maximum(0.015, mu0)
                real, alt = sigma[labels], sigma[labels ^ 1]
                cutoff = (other + real * t + 0.5 * (real**2 - alt**2)) / alt
                v = (num * v + (k - num) * ndtr(cutoff)) / k
        yield kind, v[SYN:]
    for tau in TEMPS:
        x = np.exp(tau * d)
        v = u.copy()
        for j in reversed(range(J)):
            v = (n[:, j] * v + (k - n[:, j]) * np.minimum(1.0, x[:, j] * v)) / k
        yield f"boost{tau:g}", v
        yield f"product{tau:g}", (k / (n + (k - n) * x)).prod(1)
