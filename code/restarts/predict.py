"""Predict progress and success on new scenes with the saved FetchPush ensemble."""

from pathlib import Path
import argparse
import numpy as np
from scipy.special import expit
from fetch_physics import OUT, LO, HI
from frontier import law


def transition(scene):
    x = np.atleast_2d(np.asarray(scene, dtype=float))
    if x.ndim != 2 or x.shape[1] != 3 or not np.isfinite(x).all():
        raise ValueError("expected three finite numbers per scene")
    if ((x < LO) | (x > HI)).any():
        raise ValueError("scene outside the declared test domain")
    x = (x - LO) / (HI - LO) * 2 - 1
    kernels = []
    for i in range(3):
        params = np.load(OUT / "fresh" / f"candidate-{i}.npz")
        z = x
        for layer in (0, 2, 4):
            z = z @ params[f"{layer}.weight"].T + params[f"{layer}.bias"]
            if layer < 4:
                z = z * expit(z)
        r = expit(z.clip(-50, 50))
        kernels.append(law(r[:, 0], r[:, 1:5].reshape(-1, 2, 2)))
    return np.mean(kernels, axis=0)


if __name__ == "__main__":
    cmd = argparse.ArgumentParser()
    cmd.add_argument(
        "coordinates", type=float, nargs="*", help="x, y, target displacement in meters"
    )
    args = cmd.parse_args()
    if args.coordinates:
        k = transition(args.coordinates)
        print("progress probability", k[0, 1, 0, :].sum())
        print("success probabilities, rows slow/fast, columns brake/continue")
        print(k[0, :, :, 1] / k[0].sum(-1))
    else:
        bank = np.load(OUT / "fresh" / "bank.npz")
        estimate = transition(bank["r"])
        print("mean progress", estimate[:, 1, 0, :].sum(-1).mean())
        assert np.max(abs(estimate.sum((1, 3)) - 1)) < 1e-10
        fixed = OUT / "fresh" / "fixed.npz"
        if fixed.exists():
            error = abs(estimate - np.load(fixed)["q"][: len(estimate)]).max()
            print("max difference from saved float32 predictions", error)
            assert error < 1e-5
