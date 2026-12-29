"""Simulate the two pushes and partial observations in the custom CartPole task."""

from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "challenge"
VEL = 3.0 * np.arange(-6, 7) / 20.0
THETA = 0.06
LIMIT = 12 * 2 * np.pi / 360


def move(theta, omega, cmd):
    c = np.cos(theta)
    s = np.sin(theta)
    accel = (9.8 * s - c * (np.where(cmd, 10.0, -10.0) + 0.05 * omega * omega * s) / 1.1) / (
        0.5 * (4.0 / 3.0 - 0.1 * c * c / 1.1)
    )
    return theta + 0.02 * omega, omega + 0.02 * accel


def first(x, v, a, n):
    th, w = x, v
    for _ in range(n):
        th, w = move(th, w, a)
        assert np.max(np.abs(th)) < LIMIT
    return th, w


def last(th, w, b, n):
    high = np.abs(th)
    for _ in range(n):
        th, w = move(th, w, b)
        high = np.maximum(high, np.abs(th))
    return high <= LIMIT, th, w


def indicator(th, w, kind):
    if kind == "tilt":
        return th >= 0
    if kind == "speed":
        return w >= 0
    if kind == "safe":
        return abs(th) < LIMIT / 2
    raise KeyError(kind)


def outcomes(alive, theta, target):
    if target == "survive":
        return alive
    if target == "center":
        return alive & (abs(theta) < LIMIT / 3)
    raise KeyError(target)


def enumerate_at(x, n, m, kind, target):
    z = np.zeros((len(x), 2, 2, 2, 2))
    for a in (0, 1):
        angle, omega = first(x[:, None], VEL[None, :], a, n)
        report = indicator(angle, omega, kind)
        for b in (0, 1):
            alive, th, _ = last(angle, omega, b, m)
            y = outcomes(alive, th, target)
            for o in (0, 1):
                for u in (0, 1):
                    z[:, a, o, b, u] = ((report == o) & (y == u)).mean(1)
    assert np.allclose(z.sum((2, 4)), 1.0)
    return z


def rates(x):
    return 0.5 + 0.22 * x / THETA, np.array([0.28, 0.72])


def factors(x):
    p, b = rates(x)
    return bits(p)[:, :, None, None, None] * bits(b)[None, None, :, :, None]


def bits(y):
    return np.stack([1 - y, y], -1)


def signal(v, kind):
    if kind == "direction":
        return v > 0.0
    if kind == "fast":
        return np.abs(v) > 0.45
    raise KeyError(kind)


def feedback(x):
    pa = 0.50 + 0.12 * np.where(x[:, None] >= 0.0, 1.0, -1.0) + np.array([-0.12, 0.12])
    return pa, np.array([0.28, 0.72])


def feedback_weights(x):
    a, b = feedback(x)
    return bits(a)[:, :, :, None, None, None] * bits(b)[None, None, None, :, :, None]


def conditional(x, m, target, meas):
    z = np.zeros((len(x), 2, 2, 2, 2, 2))
    initial = signal(VEL, meas)
    for a in (0, 1):
        angle, omega = first(x[:, None], VEL[None, :], a, 4)
        report = angle >= 0
        for b in (0, 1):
            alive, th, _ = last(angle, omega, b, m)
            y = outcomes(alive, th, target)

            code = 4 * initial + 2 * report + y
            hist = np.bincount(
                (code + 8 * np.arange(len(x))[:, None]).ravel(), minlength=len(x) * 8
            )
            z[:, :, a, :, b, :] = hist.reshape(len(x), 2, 2, 2) / len(VEL)
    assert np.allclose(z.sum((1, 3, 5)), 1.0)
    return z
