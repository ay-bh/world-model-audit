"""Screen CartPole tasks with an initial report about velocity."""

from pole_mechanics import *
import pandas as pd, sys, itertools

sys.path.insert(0, str(ROOT / "code" / "restarts"))
from frontier import solve
from pole_polytope import cached
from functools import lru_cache


@lru_cache(None)
def old_c(z, q):
    return solve(np.array(z), np.array(q), False)[1]


def trial(s):
    m, t, meas = s
    x = THETA * (np.arange(512) + 0.5) / 256 - THETA
    p = conditional(x, m, t, meas)
    f = feedback_weights(x)
    z = p * f
    c = z.sum((0, 1, 2))
    v = np.divide(c[:, :, 1], c.sum(-1), out=np.full((2, 2), 0.5), where=c.sum(-1) > 0)
    q = p.sum(-1)[:, :, :, :, 0, None, None] * bits(v)[None, None, None, :, :, :]
    assert q.shape == p.shape
    assert abs((z[..., 1] - (q * f)[..., 1]).sum()) < 1.0e-8
    V = abs(z - q * f).sum() / (2 * len(x))
    pa, pb = feedback(x)
    pa = bits(pa)
    pb = bits(pb)
    cap = 0.0
    for i in range(len(x)):
        for u, a in itertools.product((0, 1), repeat=2):
            margin = p[i, u, a, :, 0, :].sum()
            rr = (p[i, u, a] * pb[:, :, None] / margin).ravel()
            qq = (q[i, u, a] / margin).ravel()
            cap += pa[i, u, a] * margin * old_c(tuple(rr), tuple(qq))
    cap /= len(x)
    opt = p[..., 1].max(-1)
    got = (p[..., 1] * np.eye(2)[v.argmax(-1)]).sum(-1)
    loss = ((opt - got) * pa[:, :, :, None]).sum() / len(p)
    C = np.mean([cached(tuple(u.ravel()), tuple(w.ravel()))[1] for u, w in zip(z, q)])
    assert C <= cap + 1.0e-8
    return dict(
        steps=m,
        target=t,
        report=meas,
        V=V,
        C=C,
        upper=cap,
        gap=V - C,
        loss=loss,
        success=z[..., 1].sum() / len(p),
    )


if __name__ == "__main__":
    df = pd.DataFrame(
        list(
            map(
                trial,
                [
                    (i, j, k)
                    for i, j in [(6, "survive"), (8, "center")]
                    for k in ("direction", "fast")
                ],
            )
        )
    )
    df.to_csv(OUT / "pole-feedback-screen.csv", index=False)
    print(df.round(6).to_string(index=False))
