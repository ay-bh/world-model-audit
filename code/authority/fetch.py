"""Download and verify numeric episode files from the RW-RL robot archive."""

import argparse
import hashlib
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

DIR = Path(__file__).resolve().parent
ROOT = DIR.parents[1]
STORE = ROOT / "inputs" / "authority"
OUT = ROOT / "results" / "authority"
REV = "9290f5a96dc91ea58256e81d9ce2dd9621890b51"
BASE = f"https://huggingface.co/datasets/BodenAI/RW-RL-HIL-Dataset/resolve/{REV}/"
TASKS = {
    "pour": "pour_water_from_kettle_to_make_tea",
    "install": "install_spray_nozzle_onto_bottle",
}


TASKS.update(
    dict(
        clean="clean_stains_off_tabletop",
        fold="fold_and_stack_scattered_clothes_neatly",
        hang="hang_clothes_on_drying_rack",
        line="line_trash_can_with_trash_bag",
        plug="plug_charger_into_power_strip",
        tissue="replace_tissue_box_and_pull_out_first_tissue",
        scoop="scoop_cat_litter_into_trash_can",
    )
)
COUNTS = dict(
    pour=177, install=424, clean=384, fold=321, hang=291, line=461, plug=275, tissue=509, scoop=505
)


def files():
    for line in (DIR / "episodes.sha256").read_text().splitlines() + (
        DIR / "other.sha256"
    ).read_text().splitlines():
        sha, name = line.split()
        assert ".." not in name and name.split("/")[0] in TASKS.values()
        yield sha, name


def check(item, download=False):
    sha, name = item
    path = STORE / name
    if not path.exists() and download:
        path.parent.mkdir(parents=True, exist_ok=True)
        staging = path.with_suffix(".part")
        subprocess.run(
            [
                "curl",
                "--fail",
                "--location",
                "--silent",
                "--show-error",
                "--max-time",
                "120",
                "--connect-timeout",
                "25",
                "--retry",
                "4",
                "--retry-all-errors",
                BASE + name,
                "-o",
                str(staging),
            ],
            check=True,
        )
        if hashlib.sha256(staging.read_bytes()).hexdigest() != sha:
            raise ValueError(f"Unexpected data in {name}")
        staging.replace(path)
        time.sleep(0.35)
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise ValueError(f"Incorrect checksum for {name}")
    return path


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--download", action="store_true")
    cli.add_argument("--workers", type=int, default=3)
    cli.add_argument("--tasks", choices=list(TASKS), nargs="+", default=list(TASKS))
    args = cli.parse_args()
    keep = {TASKS[k] for k in args.tasks}
    rows = [v for v in files() if v[1].split("/")[0] in keep]
    assert len(rows) == sum(COUNTS[k] for k in args.tasks)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = pool.map(lambda pair: check(pair, args.download), rows)
        for i, path in enumerate(results, 1):
            if i % 25 == 0 or i == len(rows):
                print(i, "/", len(rows), flush=True)
