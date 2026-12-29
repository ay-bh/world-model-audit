"""Screen CartPole tasks for errors hidden when the model ignores history."""

from pole_mechanics import *
import pandas as pd, sys, itertools, os, argparse
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, str(ROOT / "code" / "restarts"))
from frontier import solve


def series(s):
    n, m, kind, target = s
    x = THETA * (np.arange(96) + 0.5) / 48 - THETA
    p = enumerate_at(x, n, m, kind, target)
    ag = factors(x)
    z = p * ag
    con = z.sum((0, 1))
    y = np.divide(con[:, :, 1], con.sum(-1), out=np.full((2, 2), 0.5), where=con.sum(-1) > 0)
    q = p.sum(-1)[:, :, :, 0, None, None] * bits(y)[None, None, :, :, :]
    assert q.shape == p.shape
    assert abs((z[:, :, :, :, 1] - (ag * q)[:, :, :, :, 1]).sum()) < 1.0e-9
    v = abs(z - q * ag).sum() / (2 * len(p))
    p1, b = rates(x)
    group = np.empty((len(x), 2))
    for i, u in enumerate(p):
        for a in (0, 1):
            real = u[a] * bits(b)[:, :, None]
            group[i, a] = solve(real.ravel(), q[i, a], False)[1]
    c = (group * bits(p1)).sum() / len(p)
    weights = bits(p1)[:, :, None]
    opt = p[:, :, :, :, 1].max(3)
    got = (p[:, :, :, :, 1] * np.eye(2)[y.argmax(-1)]).sum(3)
    loss = ((opt - got) * weights).sum() / len(p)
    return dict(
        first=n,
        second=m,
        report=kind,
        response=target,
        V=v,
        C=c,
        gap=v - c,
        loss=loss,
        success=z[:, :, :, :, 1].sum() / len(p),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    configs = list(
        itertools.product([3, 4], [4, 6, 8], ["tilt", "speed", "safe"], ["survive", "center"])
    )
    with ProcessPoolExecutor(max_workers=cli.parse_args().jobs) as pool:
        table = pd.DataFrame(list(pool.map(series, configs)))
    table.to_csv(OUT / "pole-screen.csv", index=False)
    print(table.nlargest(10, "gap").round(5).to_string(index=False))
