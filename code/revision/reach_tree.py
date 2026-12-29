"""Evaluate both recurrent models over the FetchReach observation tree."""

import os
import argparse, time, sys
from pathlib import Path
import numpy as np
from concurrent.futures import ProcessPoolExecutor
import torch
from reach_model import DATA, load
from ordinary import get_rows

RISKS = (0.025, 0.05 / 16)


def pilot_fit(path):
    with np.load(path / "pilot.npz") as f:
        r = f["r"].astype(np.int64)
    assert r.shape == (65536, 9)
    fit = np.zeros((4, 4))
    for t in range(4):
        flag = r[:, 2 * t]
        a = r[:, 2 * t + 1]
        fit[t] = (
            (0.5 + np.bincount(flag, weights=a, minlength=4))
            / (1.0 + np.bincount(flag, minlength=4))
        ).clip(0.2, 0.8)
    return fit


def intervals(r, alpha):
    return np.array(
        [get_rows(r[:, 2 * t].astype(int), r[:, 2 * t + 1], 4, alpha / 64) for t in range(4)]
    )


def reports(stage, initial):
    if stage == 0:
        return initial[:, None]
    return (torch.arange(8**stage) % 4)[None, :]


def forecast(m, x, initial):
    n = len(x)
    h = m.start(x).unsqueeze(1)
    wt = torch.ones(n, 1, dtype=x.dtype)
    eyes = torch.eye(4, dtype=x.dtype)
    choices = torch.eye(2, dtype=x.dtype)
    all_inputs = torch.cat(
        [eyes[:, None, :].expand(-1, 2, -1), choices[None, :, :].expand(4, -1, -1)], -1
    )
    for t in range(4):
        p = 8**t
        signal = reports(t, initial)
        inp = all_inputs[signal].expand(n, p, 2, 6)
        state = h.unsqueeze(2).expand(-1, -1, 2, -1)
        h = m.gru(inp.reshape(-1, 6), state.reshape(-1, m.width)).view(n, p, 2, -1)
        if t < 3:
            v = m.next(h).softmax(-1)
            wt = (wt[:, :, None, None] * v).reshape(n, -1)
            h = h.unsqueeze(3).expand(-1, -1, -1, 4, -1).reshape(n, -1, m.width)
        else:
            trust = m.success(h).squeeze(-1).sigmoid()
            wt = wt[:, :, None, None] * torch.stack((1 - trust, trust), -1)
    assert wt.shape == (n, 512, 2, 2)
    return wt, trust


# Leaf weights include the report probabilities. Only the actions remain to price.
def price(wt, initial, lo=None, hi=None):
    n = len(wt)
    v = wt.sum(-1)
    for t in (3, 2, 1, 0):
        assert v.shape == (n, 8**t, 2)
        a, b = v.unbind(-1)
        if lo is None:
            w = torch.maximum(a, b)
        else:
            sig = reports(t, initial)
            prob = lo[t][sig] if hi is None else torch.where(b > a, hi[t][sig], lo[t][sig])
            w = (1.0 - prob) * a + prob * b
        if t > 0:
            v = w.reshape(n, 8 ** (t - 1), 2, 4).sum(-1)
    return w.reshape(n)


def index(r):
    j = np.zeros(len(r), dtype=np.int64)
    for t in range(3):
        j = j * 8 + 4 * r[:, 2 * t + 1] + r[:, 2 * t + 2]
    return j


def to_tensor(a):
    return torch.from_numpy(np.ascontiguousarray(a))


@torch.inference_mode()
def compute(candidate, pilot, xx, rr, gamma, boxes, theta=None):
    n = len(rr)
    x = to_tensor(xx)
    r = to_tensor(rr.astype(np.int64))
    initial = r[:, 0]
    assert torch.equal(
        initial, 2 * (torch.hypot(x[:, 0], x[:, 1]) > 0.05).long() + (x[:, 2].abs() > 0.05).long()
    )
    table, q = forecast(candidate, x, initial)
    row = (torch.arange(n), to_tensor(index(rr.astype(np.int64))))
    loc = (*row, r[:, 7], r[:, 8])
    out = {"d": q[row].argmax(1).numpy().astype("i1"), "q_path": table[loc].numpy()}
    if pilot is not None:
        scores, p = forecast(pilot, x, initial)
        event = scores > table
        v = table * event
        out.update(s=p[row].argmax(1).numpy().astype("i1"), event=event[loc].numpy())
        if gamma is not None:
            out["gamma_price"] = price(v, initial, to_tensor(gamma)).numpy()
            out["worst"] = price(v, initial).numpy()
            for j, b in enumerate(boxes):
                out[f"box{j}"] = price(v, initial, to_tensor(b[:, 0]), to_tensor(b[:, 1])).numpy()
            assert np.max(np.abs(price(table, initial, to_tensor(gamma)).numpy() - 1)) < 1e-10
            assert np.min(out["worst"] - out["gamma_price"]) >= -1e-10
        if theta is not None:
            exact = to_tensor(np.tile(theta, (4, 1)))
            out["true_price"] = price(v, initial, exact).numpy()
    if theta is not None:
        exact = to_tensor(np.tile(theta, (4, 1)))
        out["predicted"] = price(
            table * torch.tensor([0.0, 1.0], dtype=torch.float64), initial, exact
        ).numpy()
        assert np.max(np.abs(price(table, initial, exact).numpy() - 1)) < 1e-10
    for key, w in out.items():
        assert (
            w.shape == (n,)
            and np.isfinite(w).all()
            and w.min() >= -1e-12
            and w.max() <= 1.0 + 1e-12
        ), key
    return out


def worker(path, mode):
    global C, PILOT, X, R, GAMMA, BOXES, THETA
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    C = load(path, "candidate")
    PILOT = None if mode == "reference" else load(path, "pilot")
    label = "reference" if mode == "reference" else "validation"
    with np.load(path / (label + ".npz")) as f:
        X, R = f["x"], f["r"]
    # Blind scoring fits the policy on pilot records without loading the controller.
    GAMMA = pilot_fit(path) if mode == "blind" else None
    BOXES = [intervals(R, risk) for risk in RISKS] if mode == "blind" else []
    THETA = None if mode == "blind" else np.load(path / "controller.npz")["theta"]


def process(job):
    i, j = job
    result = compute(C, PILOT, X[i:j], R[i:j], GAMMA, BOXES, THETA)
    if THETA is not None and PILOT is not None:
        return {k: result[k] for k in ["true_price", "predicted", "s", "d", "event"]}
    return result


def run(path, mode, jobs):
    start = time.monotonic()
    n = 32768 if mode == "reference" else 262144
    parts = [(i, i + 128) for i in range(0, n, 128)]
    results = []
    with ProcessPoolExecutor(max_workers=jobs, initializer=worker, initargs=(path, mode)) as ex:
        for i, row in enumerate(ex.map(process, parts)):
            results.append(row)
            if (i + 1) % 256 == 0 or i == 0:
                print(
                    mode,
                    (i + 1) * 128,
                    n,
                    round(time.monotonic() - start, 1),
                    "seconds",
                    flush=True,
                )
    arrays = {k: np.concatenate([v[k] for v in results]) for k in results[0]}
    assert all(len(v) == n for v in arrays.values())
    if mode == "oracle":
        with np.load(path / "blind_tree.npz") as data:
            for k in ("s", "d", "event"):
                assert np.array_equal(arrays.pop(k), data[k])
    np.savez_compressed(path / (mode + "_tree.npz"), **arrays)
    print(mode, "done", round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("mode", choices=["blind", "oracle", "reference", "all"])
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--data", type=Path, default=DATA)
    args = cli.parse_args()
    for mode in ["blind", "oracle", "reference"] if args.mode == "all" else [args.mode]:
        run(args.data, mode, args.jobs)
