"""Compile the robot audit solver and call it from Python."""

import csv
import subprocess
import ctypes as C
import sys
from pathlib import Path

import numpy as np
from history_tree import J, H, R, histories

DIR = Path(__file__).resolve().parent


def compile_solver(tmp):
    lib = Path(tmp).resolve() / ("auditor.dylib" if sys.platform == "darwin" else "auditor.so")
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-O3",
            "-fPIC",
            "-shared",
            str(DIR / "controlled.cpp"),
            "-o",
            str(lib),
        ],
        check=True,
    )
    run = C.CDLL(str(lib)).replay
    floats = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    ints = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
    run.argtypes = 6 * [C.c_int] + 3 * [floats] + 6 * [ints] + 2 * [floats]
    run.restype = None
    return run


def evaluate(
    run,
    p,
    q,
    mu,
    m=4,
    scheme=0,
    grid=128,
    depth=J - 1,
    active=None,
    data=None,
    schedule=None,
    other=None,
):
    if active is None:
        active = np.ones(H, dtype=np.int32)
    if data is None:
        h = y = hits = np.empty((0, J), dtype=np.int32)
        u = np.empty(0)
    else:
        h, y, hits, u = data
    n = len(u)
    assert h.shape == y.shape == hits.shape == (n, J)
    assert p.shape == q.shape == mu.shape == (R,) and active.shape == (H,)
    assert not n or (m * grid + grid < 65536 and m > 0)
    assert (m == -1 or 1 <= m <= 64) and 0 <= depth < J and scheme in (0, 1, 2) and grid >= 2
    if schedule is None:
        schedule = np.full(H, scheme, dtype=np.int32)
    if other is None:
        if n and np.any(schedule == 1):
            raise ValueError("Policy samples required at queried actions.")
        other = np.empty_like(y)
    assert schedule.shape == (H,) and schedule.min() >= 0 and schedule.max() <= 2
    assert other.shape == y.shape
    z = np.zeros(4 + n)
    run(
        J,
        m,
        grid,
        depth,
        scheme,
        n,
        *[np.ascontiguousarray(x, dtype=float) for x in (p, q, mu)],
        *[np.ascontiguousarray(x, dtype=np.int32) for x in (active, schedule, other, h, y, hits)],
        np.ascontiguousarray(u, dtype=float),
        z,
    )
    assert np.isfinite(z).all() and z.min() >= -1.0e-10 and z.max() <= 1 + 1.0e-10
    return z


def save(rows, path):
    with open(path, "w", newline="") as f:
        wr = None
        for row in rows:
            if wr is None:
                wr = csv.DictWriter(f, fieldnames=list(row))
                wr.writeheader()
            wr.writerow(row)
            f.flush()
