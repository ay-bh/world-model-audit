"""Estimate the decision loss limit across probability floors for the first refit."""

from decision_floor import *
from pole_mechanics import conditional
from concurrent.futures import ProcessPoolExecutor
import argparse

N = 1048576


def types(x):
    v = conditional(x, 8, "center", "direction")
    a = np.c_[interval(x), np.rint(v.reshape(len(x), 32) * 13)].astype(np.int16)
    return np.unique(a, axis=0, return_counts=True)


def run(jobs):
    x = np.random.default_rng(3806251371).uniform(-0.06, 0.06, N)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(types, np.split(x, 32)))
    profiles, rev = np.unique(np.vstack([p for p, _ in results]), axis=0, return_inverse=True)
    w = np.bincount(rev, weights=np.concatenate([z for _, z in results]))
    assert w.sum() == N
    ii = profiles[:, 0]
    p = profiles[:, 1:].reshape(-1, 8, 2, 2) / 13
    q = np.load(at(1) / "models.npz")["q"][0][ii].reshape(-1, 8, 2, 2)
    guess = q[..., 1].argmax(2)
    h, a, o = np.indices((2, 2, 2)).reshape(3, 8)
    first = 0.26 + 0.24 * (ii[:, None] >= 32) + 0.24 * h
    factor = np.where(a, first, 1 - first)
    other = np.arange(2)[None, None, :] != guess[:, :, None]
    prob = np.where(np.arange(2)[None, None, :] == o[None, :, None], 0.72, 0.28)
    real = p * prob[:, :, :, None] * factor[:, :, None, None]
    alt = (real * other[:, :, :, None]).sum(2)
    chosen = (real * (~other)[:, :, :, None]).sum(2)
    den = (alt + chosen).sum(2)
    assert np.max(abs(den.sum(1) - 1)) < 1.0e-11
    risk = 0.05 / 560.0
    rows = []
    for j in range(1, 281):
        u = j / 1000.0
        low = np.maximum(alt[:, :, 1] / (1 - u), den - alt[:, :, 0] / u)
        high = np.minimum(chosen[:, :, 1] / u, den - chosen[:, :, 0] / (1 - u))
        y = np.maximum(0.0, low - high).sum(1)
        avg = w @ y / N
        se = np.sqrt((w @ (y - avg) ** 2) / (N - 1) / N)
        half = np.sqrt(2 * np.log(2 / risk)) * se + 7 * np.log(2 / risk) / (3 * (N - 1)) + 1.0e-7
        rows.append(dict(eta=u, n=N, mean=avg, se=se, lower=avg - half, upper=avg + half))
    df = pd.DataFrame(rows)
    assert np.min(np.diff(df["mean"])) >= -1.0e-11
    df.to_csv(OUT / "floor-grid.csv", index=False)
    print("n, profiles", N, len(profiles))
    print(
        "last failing, point estimate, first clearing:",
        df[df.upper <= 0.05].eta.max(),
        df[df["mean"] > 0.05].eta.min(),
        df[df.lower > 0.05].eta.min(),
    )


if __name__ == "__main__":
    c = argparse.ArgumentParser()
    c.add_argument("--jobs", type=int, default=4)
    run(c.parse_args().jobs)
