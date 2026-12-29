"""Reconstruct the FetchReach controller and check logged commands and bits."""

import sys, pathlib, numpy as np
from tempfile import TemporaryDirectory
from shutil import copyfile

r = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(r / "code/revision"))
import reach_collect

d = r / "results/revision"
with TemporaryDirectory() as td:
    reach_collect.OUT = pathlib.Path(td)
    copyfile(d / "imitation.npz", reach_collect.OUT / "imitation.npz")
    pi = reach_collect.imitation()
    assert (reach_collect.OUT / "controller.npz").read_bytes() == (
        d / "controller.npz"
    ).read_bytes()
print("Re-estimated controller matches original exactly.")
m = 0
for i, (name, n) in enumerate(
    zip(
        ["imitation", "candidate", "pilot", "validation", "reference"],
        [8192, 16384, 65536, 262144, 32768],
    )
):
    rng = np.random.default_rng([2026122073, i])
    seed = rng.integers(2**32, size=n, dtype=np.uint32)
    with np.load(d / (name + ".npz")) as h:
        path = h["r"]
        x = h["x"]
        assert path.shape == (n, 9)
        assert np.array_equal(
            path[:, 0],
            (np.linalg.norm(x[:, :2], axis=1) > 0.05).astype(int) * 2 + (abs(x[:, 2]) > 0.05),
        )
        p = np.full((n, 4), 0.5) if i == 0 else pi[path[:, :8:2]]
        act = rng.uniform(size=(n, 4)) < p
        assert np.array_equal(act, path[:, 1:8:2])
        if i == 3:
            logp = np.where(act, np.log(p), np.log1p(-p)).sum(axis=1)
            ht = np.r_[-np.inf, 4 * np.log(0.2) * (1 - np.arange(4095) / 4095.0)]
            assert np.array_equal(logp[:4096] > ht, h["bits"])
            print("4096 comparison bits match direct log-space calculation.")
        m += act.size
        print(name, n, "records checked.")
print("All", m, "command draws match the stored records.")
