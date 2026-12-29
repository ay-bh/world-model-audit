"""Score single runs and independent pairs of runs from the same start."""

import numpy as np
from frontier import O, A, Y, MASK

LAM = np.asarray([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])


def score(pilot, q, pfloor=0.36):
    assert q.shape == pilot.shape and 0.0 < pfloor <= 0.5
    f = (pilot > q).astype(float)
    m = pilot[:, :, 0, :].sum(-1)
    d = q[:, :, 0, :].sum(-1)

    v = (q * f).sum(-1)
    b = v.max(axis=-1)
    p = m.clip(pfloor, 1.0)
    val = f.reshape(-1, 8)
    adv = b[:, O] - v[:, O, A]
    h = val - b.sum(1)[:, None]
    add = adv[:, :, None] * (
        2.0 / p[:, O, None] - (O[:, None] == O[None, :])[None, :, :] / p[:, O, None] ** 2
    )
    H = h[:, :, None] + add
    G = (H + H.transpose(0, 2, 1)) * 0.5
    lower = -1.0 - max(0.0, (1.0 - 2 * pfloor) / (pfloor * pfloor))
    assert G.min() >= lower - 1.0e-8

    conditional = np.divide(v, d[:, :, None], out=np.zeros_like(v), where=d[:, :, None] > 0)
    # Conditioning on the logged report hides shifts in how often each report occurs.
    naive = val - conditional[:, O, A]
    return G, val, naive, lower


def exactmean(G, z):
    return np.einsum("nij,ni,nj->n", G, z, z)


def meanalt(G, aa):
    b = aa.sum(-1)
    pure = np.divide(aa, b[:, :, None], out=np.zeros_like(aa), where=b[:, :, None] > 1e-15)
    return np.einsum("nij,nti,ntj->n", G, pure, aa)


def lcb(values, floor=-1.0, alpha=0.05):
    assert floor < 0 and 0 < alpha < 1
    assert values.min() >= floor - 1.0e-8
    n = values.shape[-1]
    answer = np.zeros(values.shape[:-1])
    for d in LAM:
        t = d / (-floor)
        a = (np.log1p(t * values).sum(-1) + np.log(alpha / len(LAM))) / n
        answer = np.maximum(answer, np.expm1(a) / t)
    return answer


def draw(z, idx, rng):
    return np.minimum(7, (z[idx].cumsum(axis=-1) < rng.uniform(size=idx.shape + (1,))).sum(-1))


def residual(q, pi, val):
    v = (q * val.reshape(-1, 2, 2, 2)).sum(-1)
    return (v[:, :, 0] * (1 - pi) + v[:, :, 1] * pi).sum(-1)


def reps(z, aa, G, floor, one, naive, clone, nunits, nrep, rng, alternate=False):
    assert nunits > 0 and nrep > 0
    b = aa.sum(-1)
    pure = np.divide(aa, b[:, :, None], out=np.zeros_like(aa), where=b[:, :, None] > 1e-15)
    all_ans = []
    for r in range(0, nrep, max(1, 160000 // nunits)):
        B = min(nrep - r, max(1, 160000 // nunits))
        i = rng.integers(0, len(z), (B, nunits))
        if alternate:
            t = (b[i].cumsum(-1) < rng.uniform(size=i.shape + (1,))).sum(-1)
            ii = 4 * i + t
            p = pure.reshape(-1, 8)
        else:
            p, ii = z, i
        u = draw(p, ii, rng)
        v = draw(p, ii, rng)
        pair = G[i, u, v]
        ix = rng.integers(0, len(z), (B, 2 * nunits))
        ixr = draw(z, ix, rng)
        solo = one[ix, ixr]
        h = naive[ix, ixr]
        naiveclone = clone[ix, ixr]
        all_ans.append(
            np.column_stack(
                [
                    pair.mean(-1),
                    lcb(pair, floor),
                    solo.mean(-1),
                    lcb(solo),
                    h.mean(-1),
                    lcb(h),
                    naiveclone.mean(-1),
                    lcb(naiveclone),
                ]
            )
        )
    return np.vstack(all_ans)
