"""Refit the robot models and rerun the feedback and replay comparisons."""

import argparse
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import pandas as pd
from fetch import OUT, TASKS
from segments import read
from history_tree import empirical, joint, tv
from oracle import projection
from feedback import results
from known_audit import one


def reproduce(item):
    task, refit, validate_projection = item
    start = time.monotonic()
    if refit:
        from fit import learn, torch

        torch.set_num_threads(1)
        if torch.get_num_interop_threads() != 1:
            torch.set_num_interop_threads(1)
        learn(task, read(task, "train")[0])
    fitted = time.monotonic()
    q = np.load(OUT / f"{task}-models.npz")
    x, _, w = read(task, "test")
    p, mu, v = empirical(x, w)
    P = joint(p, mu)
    if validate_projection:
        target = OUT / f"{task}-oracle-lp.csv"
        rows = [
            dict(task=task, model=name, tv=tv(P, joint(z, mu)), R=projection(P, z, v))
            for name, z in zip(q["name"], q["q"])
        ]
        pd.DataFrame(rows).to_csv(target, index=False)
    pd.DataFrame(list(results(task))).to_csv(OUT / f"{task}-feedback.csv", index=False)
    records = one(task)
    print(
        "DONE",
        task,
        "training",
        round(fitted - start, 2),
        "audit",
        round(time.monotonic() - fitted, 2),
        flush=True,
    )
    return records


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--frozen", action="store_true", help="reuse fitted model responses")
    ap.add_argument(
        "--skip-lp", action="store_true", help="use a previously computed reference program"
    )
    args = ap.parse_args()
    now = time.monotonic()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        records = [
            r
            for rows in pool.map(reproduce, [(k, not args.frozen, not args.skip_lp) for k in TASKS])
            for r in rows
        ]
    pd.DataFrame(records).to_csv(OUT / "direct-held-out.csv", index=False)
    print("seconds for all tasks", round(time.monotonic() - now, 2))
