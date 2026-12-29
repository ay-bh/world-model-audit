"""Find the best ordinary-log payoff for a given pilot and known model."""

import numpy as np
from history_tree import K, A, H, J


def ordered(x, i):
    return np.take_along_axis(x, i, axis=-1)


def inclusive_endpoints(w):
    e = np.cumsum(w, axis=-1).clip(0.0, 1.0)
    e[..., -1] = 1.0
    return e


def bellman_price(payoff, q, both=False):
    p = np.repeat(payoff[None, :], 1 + int(both), axis=0)
    for depth in reversed(range(J)):
        n = K**depth
        s = A * ((n - 1) // (K - 1))
        a = q[s : s + A * n]
        v = p[:, ::2] * (1 - a) + p[:, 1::2] * a
        v = v.reshape(len(p), n, A)
        p = np.stack([v[0].max(-1)] + ([v[1].min(-1)] if both else []))
    return p[:, 0]


def best_payoff(real, model, policy):
    assert np.all((model > 0) & (model < 1)), "requires positive observation kernel"
    assert np.all((real >= 0) & (real <= 1))
    w = np.ones((K**J, 1))
    s = np.ones_like(w)
    back = []
    for depth in reversed(range(J)):
        n = K**depth
        j = A * ((n - 1) // (K - 1))
        pr = real[j : j + n * A]
        qr = model[j : j + n * A]
        pi = policy[j : j + n * A].reshape(n, A, 1)
        p = np.stack([1 - pr, pr], 1)[:, :, None]
        q = np.stack([1 - qr, qr], 1)[:, :, None]
        assert np.max(abs(pi.sum(1) - 1)) < 1e-9

        # Model mass q sets the width of a segment. Real mass p scales its gain.
        W = (q * w.reshape(n * A, 2, -1)).reshape(n * A, -1)
        S = (p / q * s.reshape(n * A, 2, -1)).reshape(n * A, -1)
        order = np.argsort(-S, axis=1, kind="stable")
        W = ordered(W, order)
        S = ordered(S, order)
        e = inclusive_endpoints(W)
        tags = order >= W.shape[-1] // 2
        start = np.column_stack([np.zeros(n * A), e[:, :-1]])
        back.append((start, W, tags, q[:, :, 0]))

        S = S.reshape(n, A, -1)
        e = e.reshape(n, -1)
        # Actions share a price, so merge their slope changes at common breakpoints.
        ds = np.diff(S, axis=-1, append=0)
        ind = np.argsort(e, axis=1, kind="stable")
        e = ordered(e, ind)
        jump = ordered((pi * ds).reshape(n, -1), ind)
        w = np.diff(e, axis=-1, prepend=0)

        s = -np.cumsum(jump[:, ::-1], axis=-1)[:, ::-1]
        assert w.min() > -1.0e-13
        assert np.max(abs((w * s).sum(1) - 1)) < 1e-7

    gain = np.r_[0.0, np.cumsum((w * (s - 1)).ravel())]
    arg = np.argmax(gain)
    price = w[0, :arg].sum()
    budget = np.asarray([price])
    for start, ww, side, q in back[::-1]:
        take = np.maximum(0.0, np.minimum(ww, np.repeat(budget, A)[:, None] - start))
        m1 = (take * side).sum(1)
        m0 = (take * (~side)).sum(1)
        budget = (np.stack([m0, m1], 1) / q).clip(0.0, 1.0).ravel()
    high, low = bellman_price(budget, model, True)
    assert high - low < 1.0e-7 and abs(high - price) < 1.0e-7, (high, low, price)
    return budget, high + 1.0e-12, gain[arg]
