"""Split robot logs by episode and encode windows of commands and responses."""

from __future__ import annotations
import argparse
import hashlib
import numpy as np
import pyarrow.parquet as pq
from fetch import COUNTS, TASKS, OUT, STORE, check, files

J = 6
SPLITS = ("train", "pilot", "test")


# Remove these duplicate episodes after splitting so other episodes keep their assignments.
OMIT = {"pour": {175: 0, 176: 1}}


def file_groups(task, *, ordered=False, unfiltered=False):
    rows = [item for item in files() if item[1].split("/")[0] == TASKS[task]]
    assert len(rows) == COUNTS[task]
    order = sorted(
        range(len(rows)),
        key=lambda i: hashlib.sha256(("r1lite_1207289_" + task + "_" + str(i)).encode()).digest(),
    )
    if ordered:
        order = sorted(order)
    n = len(rows)
    ids = np.split(np.array(order), [2 * n // 5, 2 * n // 5 + n // 5])
    for name, ix in zip(SPLITS, ids):
        yield name, [(int(i), rows[i]) for i in ix if unfiltered or i not in OMIT.get(task, {})]


def load(episode, item):
    t = pq.read_table(
        check(item),
        columns=[
            "observations.state.qpos",
            "action.qpos",
            "timestamp",
            "frame_index",
            "episode_index",
            "intervention",
            "control_source",
        ],
    )
    n = t.num_rows
    assert np.array_equal(t["frame_index"].to_numpy(), np.arange(n))
    assert np.all(t["episode_index"].to_numpy() == episode)
    ts = t["timestamp"].to_numpy().astype(float)
    assert np.isfinite(ts).all() and (np.diff(ts) > 0).all()
    x = np.stack(t["observations.state.qpos"].to_numpy()).astype(float)
    a = np.stack(t["action.qpos"].to_numpy()).astype(float)
    b = t["intervention"].to_numpy().astype(bool)
    names = t["control_source"].to_numpy()
    assert np.array_equal(names, np.where(b, "intervention", "policy"))
    assert np.isfinite(a).all() and np.isfinite(x).all()
    assert x.shape == a.shape == (n, 14)
    assert n > J + 1
    return x, a, b, ts


def speed(x, scale):
    return np.sqrt((((x[1:] - x[:-1]) / scale) ** 2).mean(1))


def cuts(raw):
    x = np.concatenate([v[0] for v in raw])
    scale = x.std(0)
    assert scale.min() > 0

    response = np.concatenate([speed(v[0], scale)[1:] for v in raw])
    command = np.concatenate([speed(v[1], scale)[:-1] for v in raw])
    return scale, float(np.median(command)), float(np.median(response))


def project(values, scale, action_cut, state_cut):
    state, action, intervene, ts = values
    # Pair the command change ending at t with the state change from t to t+1.
    ca = speed(action, scale)[:-1]
    ry = speed(state, scale)[1:]
    b = intervene[1:-1]

    a = (ca > action_cut).astype(int) + 2 * b
    y = ry > state_cut
    length = len(b) // J
    index = np.arange(J * length).reshape(-1, J)
    span = ts[index[:, -1] + 2] - ts[index[:, 0] + 1]
    return (2 * a + y)[index].astype(np.uint8), span


def prepare(task):
    OUT.mkdir(parents=True, exist_ok=True)
    for name, group in file_groups(task):
        raw = [load(i, x) for i, x in group]
        if name == "train":
            scale, c, d = cuts(raw)
            print(task, "training scales", scale.round(5), "cuts", c, d)
        bits, spans = zip(*(project(v, scale, c, d) for v in raw))
        tape = np.concatenate(bits)
        spans = np.concatenate(spans)
        ep = np.repeat([i for i, x in group], [len(v) for v in bits])
        n = np.array([len(v[0]) for v in raw])
        assert len(ep) == len(tape) > 0
        print(
            task,
            name,
            len(raw),
            n.sum(),
            len(tape),
            np.quantile(spans, [0.01, 0.5, 0.99]),
            np.bincount(tape.ravel(), minlength=8) / tape.size,
            flush=True,
        )
        np.savez_compressed(
            OUT / f"{task}-{name}.npz",
            tape=tape,
            ep=ep,
            n=n,
            episode=[i for i, x in group],
            scale=scale,
            action=c,
            response=d,
            span=spans,
        )


def read(task, name):
    a = dict(np.load(OUT / f"{task}-{name}.npz"))
    tape = a["tape"].astype(np.int32)
    ids, ep, n = np.unique(a["ep"], return_inverse=True, return_counts=True)
    assert ep.ndim == 1 and len(ids) == len(a["n"])
    # Each episode gets the same total weight regardless of its window count.
    weight = 1.0 / (n[ep] * len(ids))
    assert np.isclose(weight.sum(), 1.0)
    return tape, ep, weight


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("task", nargs="+", choices=list(TASKS))
    for task in cli.parse_args().task:
        prepare(task)
