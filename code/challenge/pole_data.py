"""Generate training and validation runs for the fixed-model CartPole study."""

from pole_mechanics import *
from pole_audit import P, N, K, rows
import gymnasium as gym
import csv
import shutil, sys, argparse, subprocess, time
from concurrent.futures import ProcessPoolExecutor

WORK = OUT / "pole"
SEED = 275931064
TRAIN = 65536
NR = 65536
REPS = 24


def rng(i):
    return np.random.default_rng(np.random.SeedSequence([SEED, i]))


def where(i):
    assert 2 <= i <= REPS + 1
    return WORK / ("primary" if i == 2 else f"group-{i}")


def plain(i):
    r = rng(i)
    n = TRAIN if i == 0 else N + P
    x = r.uniform(-THETA, THETA, n)
    w = VEL[r.integers(len(VEL), size=n)]
    h = (w > 0.0).astype(np.int8)
    pa, pb = feedback(x)
    ua = pa[np.arange(n), h]
    a = r.random(n) < ua
    th, vel = first(x, w, a, 4)
    o = (th >= 0).astype(np.int8)
    ub = pb[o]
    b = r.random(n) < ub
    alive, th, vel = last(th, vel, b, 6)
    ok, end, _ = last(th, vel, b, 2)
    center = alive & ok & (abs(end) < LIMIT / 3)
    rec = np.column_stack([h, a, o, b, center, alive]).astype(np.int8)
    if i == 0:
        return x, rec
    D = np.where(a, ua, 1 - ua) * np.where(b, ub, 1 - ub)
    t = np.r_[np.linspace(0.0, 0.05, K // 16 + 1)[:-1], np.geomspace(0.05, 1.0, 15 * K // 16 + 1)]
    return x, rec, D[P : P + K] > t[:-1]


def validate():
    env = gym.make("CartPole-v1").unwrapped
    r = rng(80)
    trials = 0
    maxtheta = 0.0
    for x in np.r_[-0.06, 0.0, 0.06, r.uniform(-0.06, 0.06, 61)]:
        for j, u in enumerate(VEL):
            for a in (0, 1):
                t, w = first(x, u, a, 4)
                for b in (0, 1):
                    good6, t6, w6 = last(t, w, b, 6)
                    good8, t8, w8 = last(t, w, b, 8)
                    env.reset(seed=80)
                    env.state = np.array([0.0, 0.0, x, u])
                    terminal = 13
                    for h in range(1, 13):
                        _, _, stop, _, _ = env.step(a if h <= 4 else b)
                        if h == 4:
                            assert not stop and (env.state[2] >= 0) == (t >= 0)
                        if stop:
                            terminal = h
                            break
                        if h in (4, 10, 12):
                            ref = {4: t, 10: t6, 12: t8}[h]
                            maxtheta = max(maxtheta, abs(env.state[2] - ref))
                    assert (terminal > 10) == good6 and (terminal > 12) == good8
                    assert (terminal > 12 and abs(env.state[2]) < LIMIT / 3) == (
                        good8 and abs(t8) < LIMIT / 3
                    )
                    trials += 1
    env.close()
    assert trials == 3328 and maxtheta < 1e-12
    print(
        "Gymnasium", gym.__version__, trials, "replays, max angle discrepancy", maxtheta, flush=True
    )
    return trials, maxtheta


def packet(i):
    dst = where(i)
    dst.mkdir(parents=True, exist_ok=True)
    x, z, marked = plain(i)
    for f in ("audit.csv", "fits.npz"):
        (dst / f).unlink(missing_ok=True)
    np.savez_compressed(dst / "logs.npz", x=x, records=z, bits=marked)
    shutil.copyfile(WORK / "models.npz", dst / "models.npz")
    shutil.copyfile(Path(__file__).with_name("pole_audit.py"), dst / "pole_audit.py")
    assert {v.name for v in dst.iterdir()} == {"models.npz", "logs.npz", "pole_audit.py"}
    subprocess.run([sys.executable, "-B", "-I", "pole_audit.py", "--cache"], cwd=dst, check=True)
    assert len((dst / "audit.csv").read_text().splitlines()) == 41
    return i


def main(jobs):
    st = time.monotonic()
    WORK.mkdir(parents=True, exist_ok=True)
    validate()
    x, z = plain(0)
    q = np.array([[rows(x, z, t, hist) for hist in (False, True)] for t in range(2)])
    np.savez(WORK / "models.npz", q=q)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for i in pool.map(packet, range(2, 2 + REPS)):
            if (i - 1) % 4 == 0:
                print("isolated", i - 1, round(time.monotonic() - st, 2), flush=True)
    with (OUT / "pole-scores.csv").open("w", newline="") as f:
        w = csv.writer(f)
        for i in range(2, 2 + REPS):
            with (where(i) / "audit.csv").open() as inp:
                reader = csv.reader(inp)
                header = next(reader)
                if i == 2:
                    w.writerow(["replicate", *header])
                for row in reader:
                    w.writerow([i - 1, *row])
    print("Training and isolated validation complete", time.monotonic() - st)


if __name__ == "__main__":
    cmd = argparse.ArgumentParser()
    cmd.add_argument("--jobs", type=int, default=4)
    main(cmd.parse_args().jobs)
