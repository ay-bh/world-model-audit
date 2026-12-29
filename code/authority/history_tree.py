"""Encode robot histories and estimate command and response probabilities."""

from functools import lru_cache
import numpy as np
from segments import J

A = 4
K = 8
H = (K**J - 1) // (K - 1)
R = A * H


def histories(tape):
    n = np.zeros(len(tape), np.int32)
    hist = np.empty(tape.shape, dtype=np.int32)
    for j in range(tape.shape[1]):
        word = tape[:, j]
        # Choose the row before appending the current response bit.
        hist[:, j] = A * n + word // 2
        n = K * n + 1 + word
    assert hist.max() < R and tape.shape[1] == J
    return hist, np.ascontiguousarray(tape % 2, dtype=np.int32), n - H


@lru_cache(None)
def suffix(depth):
    assert 0 <= depth < J
    target = np.zeros(H, dtype=int)
    for j in range(J):
        n = K**j
        base = (n - 1) // (K - 1)
        r = K ** min(depth, j)
        target[base : base + n] = (r - 1) // (K - 1) + np.arange(n) % r
    return (A * target[:, None] + np.arange(A)).ravel()


def frequencies(tape, weights=None, y=None):
    row, obs, _ = histories(tape)
    if y is None:
        y = obs
    w = (
        np.ones_like(y, dtype=float)
        if weights is None
        else np.broadcast_to(weights[:, None], y.shape)
    )
    a = np.bincount(row.ravel(), weights=w.ravel(), minlength=R)
    b = np.bincount(row.ravel(), weights=(w * y).ravel(), minlength=R)
    return a, b


def hierarchy(a, b, depth, prior=8.0, reps=1):
    z = None
    for d in range(depth + 1):
        idx = suffix(d)
        c = np.bincount(idx, weights=a)
        v = np.bincount(idx, weights=b)
        ss = 1.0 if not d else prior
        z = (v[idx] + ss * (0.5 if z is None else z)) / (c[idx] * reps + ss)

    return z


def behavior(a, depth, prior=8.0):
    mu = None
    for d in range(depth + 1):
        idx = suffix(d)
        c = np.bincount(idx, weights=a)
        x = c[idx].reshape(-1, A)
        ss = 2.0 if not d else prior
        mu = (x + ss * (0.25 if mu is None else mu)) / (x.sum(1)[:, None] + ss)
    return mu.ravel()


def empirical(tape, weight):
    a, b = frequencies(tape, weight)
    p = np.divide(b, a, out=np.full_like(b, 0.5), where=a > 0)
    v = a.reshape(-1, A)
    den = v.sum(-1, keepdims=True)
    policy = np.divide(v, den, out=np.full_like(v, 0.25), where=den > 0)
    assert np.allclose(policy.sum(-1), 1.0) and abs(a.sum() - J) < 1.0e-10
    return p, policy.ravel(), a


def fit_pilot(real, q, seed, depth=2, count=1, weights=None):
    row, y, _ = histories(real)
    hits = np.random.default_rng(seed).binomial(count, q[row])
    a, b = frequencies(real, weights)
    _, f = frequencies(real, weights, hits)
    return (hierarchy(a, b, depth), hierarchy(a, f, depth, reps=count), behavior(a, depth))


def joint(q, policy):
    m = np.empty(H + K**J)
    m[0] = 1.0
    for t in range(J):
        n = K**t
        base = (n - 1) // (K - 1)
        u = slice(A * base, A * (base + n))
        values = m[base : base + n, None] * policy[u].reshape(n, A)
        x = values.ravel()
        m[2 * u.start + 1 : 2 * u.stop + 1 : 2] = x * (1 - q[u])
        m[2 * u.start + 2 : 2 * u.stop + 1 : 2] = x * q[u]
    assert np.isclose(m[H:].sum(), 1)
    return m[H:]


def tv(p, q):
    return np.abs(p - q).sum() / 2.0
