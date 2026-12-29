"""Compute trajectory error and ordinary-log limits across FetchPush settings."""

from pathlib import Path
import numpy as np
from fit_push import *
from frontier import O, A, Y, solve
from concurrent.futures import ProcessPoolExecutor, as_completed
from time import perf_counter

TEST = SPLIT["test"]
EXTRA_BETA = {
    "center": np.exp(-4 * np.linspace(-1.0, 1.0, 9) ** 2),
    "wide": np.exp(4 * np.linspace(-1.0, 1.0, 9) ** 2),
}
SHIFTS = ("-2", "-1", "0", "1", "2")
POLICY = "correct"


def design(name, shift, pol):
    pi = supervisor(pol)
    k = kernel(weights=EXTRA_BETA[shift]) if shift in EXTRA_BETA else kernel(int(shift))
    if name == "physics":
        q = kernel()
    elif name == "switch":
        q = kernel()[:, :, ::-1]
    elif name == "crossed":
        q = np.load(OUT / "model-mlp.npz")["q"][:, :, ::-1]
    else:
        q = np.load(OUT / f"model-{name}.npz")["q"]
    return k, q, pi


def main_jobs():
    return [(name, b, POLICY) for name in ("physics", "blind", "bin", "mlp") for b in SHIFTS]


def extra_jobs():
    return [
        (name, b, pol)
        for (name, b) in [("switch", "0"), ("crossed", "0"), ("mlp", "center"), ("mlp", "wide")]
        for pol in ("flat", "correct")
    ]


def run(name, shift, pol):
    t0 = perf_counter()
    k, q, pi = design(name, shift, pol)
    k, q, pi = k[TEST], q[TEST], pi[TEST]
    z = joint(k, pi)
    w = joint(q, pi)
    v = np.abs(z - w).sum(-1) / 2
    r, c, f, g, aa = map(np.asarray, zip(*(solve(a, b) for a, b in zip(z, q))))
    assert np.max(np.abs(v - np.sum((z - w).clip(min=0), 1))) < 2.0e-10
    assert np.max(r - c) < 1.0e-6 and np.max(c - v) < 1.0e-6 and np.max(c - 2 * r + r * r) < 1.0e-6
    assert np.max(abs((z * g).sum(-1) - c)) < 1.0e-7
    assert np.max(abs((z * f).sum(-1) - r)) < 1.0e-7
    se = (v - c).std(ddof=1) / np.sqrt(len(v))
    label = f"{name}_{shift}_{pol}"
    np.savez_compressed(OUT / f"oracle-{label}.npz", v=v, r=r, c=c, f=f, g=g, aa=aa)
    return (
        label,
        np.round([r.mean(), c.mean(), v.mean(), (v - c).mean(), se], 6),
        round(perf_counter() - t0, 1),
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=5)
    ap.add_argument("--start", type=int, default=0)
    args = ap.parse_args()
    tasks = (main_jobs() + extra_jobs())[args.start :]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(run, *args1) for args1 in tasks]
        for result in as_completed(work):
            print(*result.result(), flush=True)
