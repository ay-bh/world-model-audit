"""Reproduce the experiments, tables and figures in the paper."""

from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import time

TAG = "v1.0.0"
REPOSITORY = "ay-bh/world-model-audit"
DATA = Path("data.zip")
DATA_HASH = "928738932bb12d31b358ce4dfeee33e9e232c44532c927e6e663549f9c859771"
BASE = Path(__file__).resolve().parent
os.chdir(BASE)
for k in (
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
):
    os.environ[k] = "1"


def call(cmd):
    print("+", *cmd, flush=True)
    t = time.monotonic()
    subprocess.run(cmd, check=True)
    print("seconds", round(time.monotonic() - t, 2), flush=True)


def py(path, *a):
    call([sys.executable, "-B", "code/" + path + ".py", *a])


def reach_log(name, *a):
    call([sys.executable, "-B", "diagnostics/reach/" + name + ".py", *a])


def checksum(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def manifest():
    pairs = {}
    for record in Path("data.sha256").read_text().splitlines():
        digest, name = record.split("  ", 1)
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or name in pairs:
            raise ValueError("Invalid data manifest")
        pairs[name] = digest
    return pairs


def verify():
    files = manifest()
    for name, digest in files.items():
        path = Path(name)
        if not path.is_file():
            raise SystemExit(f"Missing {name}. Run python reproduce.py setup.")
        if checksum(path) != digest:
            raise SystemExit(
                f"Changed data file: {name}. Use a fresh checkout to restore the original."
            )
    print(f"Verified {len(files)} files.")


def setup():
    files = manifest()
    if not DATA.is_file():
        url = f"https://github.com/{REPOSITORY}/releases/download/{TAG}/data.zip"
        if not shutil.which("gh"):
            raise SystemExit(f"Download {url} into the repository root, then retry.")
        with TemporaryDirectory(dir=BASE) as tmp:
            result = subprocess.run(
                [
                    "gh",
                    "release",
                    "download",
                    TAG,
                    "--repo",
                    REPOSITORY,
                    "--pattern",
                    DATA.name,
                    "--dir",
                    tmp,
                ]
            )
            if result.returncode:
                raise SystemExit(f"Download {url} into the repository root, then retry.")
            source = Path(tmp) / DATA.name
            if checksum(source) != DATA_HASH:
                raise SystemExit("Release checksum mismatch.")
            source.replace(DATA)
    if checksum(DATA) != DATA_HASH:
        raise SystemExit("Unexpected data.zip checksum.")
    with ZipFile(DATA) as bundle:
        if sorted(bundle.namelist()) != sorted([*files, "ATTRIBUTION.txt"]):
            raise SystemExit("Unexpected data.zip contents.")
        for name, digest in files.items():
            dest = Path(name)
            if dest.is_symlink() or not dest.resolve().is_relative_to(BASE):
                raise SystemExit(f"Invalid path: {name}")
            if dest.exists() and checksum(dest) != digest:
                raise SystemExit(f"Refusing to overwrite {name}. Use a fresh checkout.")
        for name in files:
            dest = Path(name)
            if not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                with bundle.open(name) as src, dest.open("xb") as out:
                    shutil.copyfileobj(src, out)
    verify()


def compare():
    import numpy as np, pandas as pd

    expected = {p.relative_to("reference") for p in Path("reference").rglob("*.csv")}
    assert len(expected) == 84, "Incomplete reference set"
    for entry in sorted(Path("reference").rglob("*.csv")):
        got = Path("results") / entry.relative_to("reference")
        a, b = [pd.read_csv(p) for p in (entry, got)]
        if a.columns.tolist() != b.columns.tolist() or a.shape != b.shape:
            raise ValueError(got)
        level = 0.0
        for k in a:
            if a[k].dtype.kind in "iuf":
                level = max(level, np.max(np.abs(a[k] - b[k]).fillna(0)))
                if not np.allclose(a[k], b[k], rtol=2e-6, atol=2e-7, equal_nan=True):
                    raise RuntimeError(
                        f"Difference in {got}, column {k}. Check solver and CPU versions."
                    )
            elif not (a[k].fillna("") == b[k].fillna("")).all():
                raise ValueError((got, k))
        print("match", got, "max absolute delta", float(level))


def main():
    c = argparse.ArgumentParser(description="Run the world model audit.")
    c.add_argument(
        "mode",
        nargs="?",
        choices=["setup", "verify", "quick", "cached", "full", "compare"],
        default="quick",
    )
    c.add_argument(
        "--jobs",
        type=int,
        default=4,
        help="worker processes for fitting and LP calculations",
    )
    c.add_argument("--physics-jobs", type=int, default=6)
    a = c.parse_args()
    if a.mode == "setup":
        return setup()
    if a.mode == "verify":
        return verify()
    if not Path("reference").is_dir():
        raise SystemExit("Run python reproduce.py setup first.")
    if not __debug__:
        raise SystemExit("Run Python without -O so all checks execute.")
    if a.mode == "compare":
        return compare()
    workers = str(a.jobs)
    if min(a.jobs, a.physics_jobs) < 1:
        raise SystemExit("Choose at least one worker")
    if a.mode == "full":
        py("authority/fetch", "--download")
        py("authority/content")
        py(
            "authority/segments",
            "pour",
            "install",
            "clean",
            "fold",
            "hang",
            "line",
            "plug",
            "tissue",
            "scoop",
        )
        py("restarts/regenerate", "--jobs", str(a.physics_jobs))
        py("challenge/confirm_data", "--jobs", str(a.physics_jobs))
        py("challenge/offset_data", "--jobs", str(a.physics_jobs))
        py("challenge/single_data", "--jobs", str(a.physics_jobs))
        py("challenge/budget_data", "--jobs", str(a.physics_jobs))
        py("revision/reach_collect", "--jobs", str(a.physics_jobs))
    if a.mode in ("cached", "full"):
        py("authority/replicate", "--jobs", workers)
        py("restarts/fit_push")
        py("restarts/push_jobs", "--jobs", workers)
        py("restarts/grid_report")
        py("restarts/fresh_eval", "--jobs", str(min(a.jobs, 3)))
        py("restarts/classifier_reference")
        py("challenge/recoding")
        py("challenge/confirm_eval", "--jobs", workers)
        py("challenge/scenarios", "--jobs", workers)
        py("challenge/offset_eval", "--jobs", workers)
        py("challenge/crosscheck", "--jobs", workers)
        py("challenge/bitlog")
        py("challenge/single_eval", "--jobs", workers)
        py("challenge/pilot_check")
        py("challenge/sparse")
        py("challenge/budget_eval", "--jobs", workers)
        py("challenge/rate_check")
        py("challenge/score_loss")
        py("challenge/budget_controls")
        py("challenge/sparse_verify", "--jobs", workers)
        py("challenge/pole_screen", "--jobs", workers)
        py("challenge/pole_feedback_screen")
        py("challenge/pole_data", "--jobs", workers)
        py("challenge/pole_reference", "--jobs", workers)
        py("challenge/pole_controls", "--jobs", workers)
        py("challenge/pole_check", "--jobs", workers)
        py("challenge/decision_data", "--jobs", workers)
        py("challenge/decision_reference", "--jobs", workers)
        py("challenge/decision_controls", "--jobs", workers)
        py("challenge/decision_floor")
        py("challenge/floor_interval", "--jobs", workers)
        py(
            "challenge/sensitivity",
            "--jobs",
            workers,
            *(["--remake"] if a.mode == "full" else []),
        )
        py("challenge/replay_bound")
        py("challenge/replay_profile")
        py("challenge/replay_calibration", "--jobs", workers)
        py("challenge/archives", "both", "--jobs", workers)
        py("challenge/known_truth", "--jobs", workers)
        py("revision/reach_model")
        py("revision/reach_tree", "all", "--jobs", workers)
        py("revision/reach_audit", "all")
        py("revision/reach_replay")
        os.environ["JOBS"] = workers
        reach_log("prepare")
        reach_log("price")
    # Quick starts here. Of the 84 tables compared below, it rebuilds nine.
    py("revision/ordinary_run", ".")
    py("revision/independent", ".")
    py("revision/smooth")
    py("revision/smooth_calibration", ".")
    py("revision/uniform")
    py("revision/smooth_budget")
    py("revision/reach_independent")
    py("revision/reach_gap")
    reach_log("prepare")
    reach_log("validate", "results/revision")
    reach_log("validate")
    call([sys.executable, "-B", "verification/score.py", "."])
    py("challenge/tolerance")
    py("challenge/counts")
    py("challenge/support_check")
    py("challenge/loss_check")
    py("restarts/decision_control")
    py("restarts/frontier")
    py("restarts/predict")
    compare()
    py("paper_tables")
    py("challenge/paper_results")
    py("challenge/budget_tables")
    py("challenge/decision_tables")
    py("revision/tables")
    py("revision/power_figure")
    py("revision/cart_figure")
    py("revision/access_check")
    py("revision/gap_check")
    print("complete", a.mode)


if __name__ == "__main__":
    main()
