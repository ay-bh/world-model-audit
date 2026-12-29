"""Refit CartPole models and generate fresh pilot and validation data for each fit."""

from pole_mechanics import *
from pole_audit import K, P, N, rows
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse, sys, csv, subprocess, shutil, time

BASE = OUT / "decisions"
SEED = 190651702
TRAIN = 65536
GROUPS = 24
NR = 65536


def at(i):
    assert 1 <= i <= GROUPS
    return BASE / ("primary" if i == 1 else f"group-{i}")


def generate(i):
    n = TRAIN + P + N
    r = np.random.default_rng(np.random.SeedSequence([SEED, i]))
    x = r.uniform(-THETA, THETA, n)
    w = VEL[r.integers(len(VEL), size=n)]
    h = (w > 0.0).astype(np.int8)
    t, u = feedback(x)
    pa = t[np.arange(n), h]
    a = r.random(n) < pa
    t0, v0 = first(x, w, a, 4)
    o = (t0 >= 0.0).astype(np.int8)
    pb = u[o]
    b = r.random(n) < pb
    live, angle, _ = last(t0, v0, b, 8)
    y = outcomes(live, angle, "center")
    log = np.column_stack([h, a, o, b, y]).astype(np.int8)
    issued = np.where(a, pa, 1.0 - pa) * np.where(b, pb, 1.0 - pb)
    preset = np.r_[np.linspace(0.0, 0.05, 257)[:-1], np.geomspace(0.05, 1.0, 3841)][:-1]
    bit = issued[TRAIN + P : TRAIN + P + K] > preset
    return x, log, bit


def run(i):
    x, records, bit = generate(i)
    Q = np.stack([rows(x[:TRAIN], records[:TRAIN], 0, h) for h in (False, True)])
    dst = at(i)
    dst.mkdir(parents=True, exist_ok=True)
    for item in ("decision.csv", "fits.npz"):
        (dst / item).unlink(missing_ok=True)
    np.savez_compressed(dst / "logs.npz", x=x[TRAIN:], records=records[TRAIN:], bits=bit)
    np.savez(dst / "models.npz", q=Q)
    # The isolated scorer gets frozen models, ordinary records and bits.
    for file in ("pole_audit.py", "decision_audit.py"):
        shutil.copyfile(Path(__file__).with_name(file), dst / file)
    assert {f.name for f in dst.iterdir()} == {
        "logs.npz",
        "models.npz",
        "pole_audit.py",
        "decision_audit.py",
    }
    subprocess.run(
        [sys.executable, "-I", "-B", "decision_audit.py", "--cache"], cwd=dst, check=True
    )
    return i


def main(jobs):
    start = time.monotonic()
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        ids = list(pool.map(run, range(1, GROUPS + 1)))
    assert ids == list(range(1, GROUPS + 1))
    with (OUT / "decision-scores.csv").open("w", newline="") as f:
        w = csv.writer(f)
        for i in ids:
            with (at(i) / "decision.csv").open() as inp:
                reader = csv.reader(inp)
                head = next(reader)
                if i == 1:
                    w.writerow(["replicate", *head])
                for row in reader:
                    w.writerow([i, *row])
    print("Done", len(ids), "refits, isolated scoring time", time.monotonic() - start)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    main(parser.parse_args().jobs)
