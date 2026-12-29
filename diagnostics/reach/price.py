"""Compare FetchReach event prices with and without the logged action constraints."""

from pathlib import Path
import sys, time, os, math, csv
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import torch

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D / "modules"))
from reach_tree import forecast, index
from reach_model import load

IN = D / "inputs"
OUT = D / "outputs"
STAKES = np.asarray([0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95])


def setup():
    global P, Q, X, R
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    P = load(IN, "pilot")
    Q = load(IN, "candidate")
    with np.load(IN / "records.npz") as a:
        assert set(a.files) == {"x", "r"}
        X = a["x"]
        R = a["r"].astype(np.int64)
    assert R.shape == (262144, 9)


def prices(weight, rows):
    m = len(rows)
    ar = np.arange(m)
    hist = index(rows)
    v = weight.sum(axis=-1)
    vf = v.copy()
    penalty = np.zeros(m)
    for step in range(3, -1, -1):
        assert v.shape == (m, 8**step, 2)
        prefix = hist // (8 ** (3 - step))
        cmd = rows[:, 2 * step + 1]
        w = np.maximum(v[:, :, 0], v[:, :, 1])
        penalty += w[ar, prefix] - v[ar, prefix, cmd]
        wf = np.maximum(vf[:, :, 0], vf[:, :, 1])
        # Fix the logged action on the observed path and maximize freely elsewhere.
        wf[ar, prefix] = vf[ar, prefix, cmd]
        if step:
            v = w.reshape(m, 8 ** (step - 1), 2, 4).sum(axis=-1)
            vf = wf.reshape(m, 8 ** (step - 1), 2, 4).sum(axis=-1)
    a = w[:, 0]
    b = wf[:, 0]
    assert np.min(b) >= 0 and np.min(a - b) > -5e-14 and np.max(a) < 1 + 5e-14
    assert np.max(np.abs((a - penalty) - b)) < 5e-14
    return a, b


@torch.inference_mode()
def batch(start):
    ix = slice(start, start + 128)
    r = R[ix]
    x = torch.from_numpy(X[ix].copy())
    first = torch.from_numpy(r[:, 0].copy())
    q = forecast(Q, x, first)[0].numpy()
    p = forecast(P, x, first)[0].numpy()
    event = p > q
    path = (np.arange(len(r)), index(r), r[:, 7], r[:, 8])
    free, forced = prices(q * event, r)
    hit = event[path]
    assert np.min(forced - hit * q[path]) > -1e-13
    return np.column_stack((hit, free, forced, q[path]))


def lower(scores, risk):
    assert len(scores) == 262144 and np.all((scores >= -1 - 1e-12) & (scores <= 1 + 1e-12))
    vals = [
        np.expm1((np.log1p(b * scores).sum() + np.log(risk / len(STAKES))) / len(scores)) / b
        for b in STAKES
    ]
    return max(vals) - 1e-7


if __name__ == "__main__":
    t = time.monotonic()
    OUT.mkdir(exist_ok=True)
    with ProcessPoolExecutor(
        max_workers=int(os.environ.get("JOBS", "4")), initializer=setup
    ) as pool:
        parts = []
        for i, y in enumerate(pool.map(batch, range(0, 262144, 128))):
            parts.append(y)
            if (i + 1) % 128 == 0 or i == 0:
                print(
                    "processed",
                    (i + 1) * 128,
                    "seconds",
                    round(time.monotonic() - t, 1),
                    flush=True,
                )
    hit, free, forced, q = np.vstack(parts).T
    np.savez_compressed(OUT / "details.npz", hit=hit, free=free, forced=forced, q=q)
    with (OUT / "bounds.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "price",
                "n",
                "risk",
                "event_mean",
                "price_mean",
                "score_mean",
                "score_se",
                "unclipped",
                "lower",
                "guard",
            ]
        )
        for name, x in [("unrestricted maximum", free), ("log-compatible maximum", forced)]:
            for risk in (0.025, 0.05 / 16):
                g = hit - x
                val = lower(g, risk)
                line = [
                    name,
                    len(g),
                    risk,
                    hit.mean(),
                    x.mean(),
                    g.mean(),
                    g.std(ddof=1) / np.sqrt(len(g)),
                    val,
                    max(0, val),
                    1e-7,
                ]
                w.writerow(line)
                print(*line)
    print("elapsed", time.monotonic() - t)
