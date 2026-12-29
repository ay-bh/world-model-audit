"""Regenerate the initial FetchPush runs and the independent validation data."""

from concurrent.futures import ProcessPoolExecutor
from time import monotonic
from fetch_physics import build_shard, complete, N
from fresh_scene import NBLOCK, PILOTS, run_shard, complete as finish
import argparse


def initial(k):
    build_shard(k, 6, N)
    return k


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=6)
    args = cli.parse_args()
    start = monotonic()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(initial, range(6)))
    complete(6, N, 12)
    end = monotonic()
    print("original seconds", end - start, flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        work = [
            k
            for i in range(max(NBLOCK, PILOTS))
            for k in (([NBLOCK + i] if i < PILOTS else []) + ([i] if i < NBLOCK else []))
        ]
        for k in pool.map(run_shard, work):
            print("fresh block", k, flush=True)
    finish()
    print("fresh seconds", monotonic() - end, flush=True)
