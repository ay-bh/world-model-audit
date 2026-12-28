import os, time, argparse, hashlib
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results/revision"
OUT.mkdir(parents=True, exist_ok=True)
N = (8192, 16384, 65536, 262144, 32768)
LABELS = ("imitation", "candidate", "pilot", "validation", "reference")
STEPS = (12, 13, 12, 13)
SEED = 2026122073
K = 4096
FLAGS = np.array([[0, 0], [0, 1], [1, 0], [1, 1]], dtype=np.float32)


def draws(s):
    rng = np.random.default_rng(np.random.SeedSequence([SEED, s]))
    return rng.integers(2**32, size=N[s], dtype=np.uint32), rng.random((N[s], 4))


def initialize():
    import gymnasium as gym
    import gymnasium_robotics as rob
    import mujoco

    assert (gym.__version__, rob.__version__, mujoco.__version__) == ("1.4.0", "1.4.2", "3.3.7")
    gym.register_envs(rob)
    env = gym.make("FetchReach-v4")
    assert env.spec.max_episode_steps == 50 and env.unwrapped.distance_threshold == 0.05
    return env


def run_one(env, seed, u, policy, other=False):
    obs, _ = env.reset(seed=int(seed))
    x = obs["desired_goal"] - obs["achieved_goal"]
    obs0 = obs["achieved_goal"].copy()
    log = np.empty(9, dtype=np.int8)
    teach = np.empty(4, dtype=np.int8)
    delta = x.copy()
    cmd = np.zeros(4)
    for t, nstep in enumerate(STEPS):
        horizontal = np.hypot(delta[0], delta[1])
        vertical = abs(delta[2])
        f = 2 * int(horizontal > 0.05) + int(vertical > 0.05)
        a = int(u[t] < policy[f])
        if t == 3 and other:
            a = 1 - a
        log[2 * t : 2 * t + 2] = f, a
        teach[t] = int(vertical > horizontal)
        for j in range(nstep):
            if a:
                cmd[0] = cmd[1] = 0.0
                cmd[2] = 2 * delta[2]
            else:
                cmd[0] = 2 * delta[0]
                cmd[1] = 2 * delta[1]
                cmd[2] = 0.0
            np.clip(cmd, -1.0, 1.0, out=cmd)
            obs, reward, term, trunc, info = env.step(cmd)
            assert not term and trunc == (t == 3 and j == nstep - 1)
            delta = obs["desired_goal"] - obs["achieved_goal"]
    log[8] = int(info["is_success"])
    assert (np.linalg.norm(delta) < 0.05) == bool(log[8])
    assert np.allclose(obs["desired_goal"] - obs0, x, atol=0, rtol=0)
    return x, log, teach, obs0


def shard(job):
    s, begin, end, policy, cache = job
    f = Path(cache) / f"{s}-{begin}-{end}.npz"
    if f.exists():
        with np.load(f) as h:
            assert np.array_equal(h["policy"], policy) and len(h["x"]) == end - begin
        return begin, end
    e = initialize()
    seeds, u = draws(s)
    x = np.empty((end - begin, 3))
    r = np.empty((end - begin, 9), dtype=np.int8)
    label = np.empty((end - begin, 4), dtype=np.int8)
    other = np.zeros(end - begin, dtype=np.int8)
    origin = None
    for j, i in enumerate(range(begin, end)):
        x[j], r[j], label[j], init = run_one(e, seeds[i], u[i], policy)
        if origin is None:
            origin = init
        assert np.array_equal(init, origin)
        if s == 4:
            y, z, _, _ = run_one(e, seeds[i], u[i], policy, True)
            assert np.array_equal(x[j], y) and np.array_equal(r[j, :7], z[:7]) and z[7] != r[j, 7]
            other[j] = z[8]
        if i < 16:
            y, z, _, _ = run_one(e, seeds[i], 1.0 - r[j, 1:8:2], policy)
            assert np.array_equal(x[j], y) and np.array_equal(z, r[j])
    e.close()
    w = f.with_suffix(".tmp.npz")
    np.savez(w, x=x, r=r, label=label, other=other, origin=origin, policy=policy)
    w.replace(f)
    return begin, end


def imitation():
    import torch

    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.manual_seed(7300)
    with np.load(OUT / "imitation.npz") as a:
        X = torch.tensor(FLAGS[a["r"][:, 0:8:2].ravel()])
        Y = torch.tensor(a["teacher"].ravel(), dtype=torch.float32)
    policy = torch.nn.Sequential(torch.nn.Linear(2, 16), torch.nn.Tanh(), torch.nn.Linear(16, 1))
    optim = torch.optim.Adam(policy.parameters(), lr=0.003)
    for _ in range(20):
        for ids in torch.randperm(len(Y)).split(256):
            optim.zero_grad()
            loss = torch.nn.functional.binary_cross_entropy_with_logits(
                policy(X[ids]).view(-1), Y[ids]
            )
            loss.backward()
            optim.step()
    with torch.no_grad():
        theta = 0.2 + 0.6 * torch.sigmoid(policy(torch.tensor(FLAGS)).double().ravel()).numpy()
    assert np.all((theta >= 0.2) & (theta <= 0.8))
    np.savez(
        OUT / "controller.npz",
        theta=theta,
        **{k: v.detach().numpy() for k, v in policy.state_dict().items()},
    )
    return theta


def collect(s, policy, workers, cache):
    start = time.monotonic()
    label = LABELS[s]
    n = N[s]

    jobs = [(s, i, min(i + 512, n), policy, str(cache)) for i in range(0, n, 512)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for j, (_, end) in enumerate(pool.map(shard, jobs)):
            if j == 0 or (j + 1) % 16 == 0 or end == n:
                print(label, end, n, round(time.monotonic() - start, 2), "seconds", flush=True)
    x = np.empty((n, 3))
    r = np.empty((n, 9), np.int8)
    teacher = np.zeros((n, 4), np.int8)
    alt = np.zeros(n, np.int8)
    origin = None
    for _, i, j, _, _ in jobs:
        with np.load(cache / f"{s}-{i}-{j}.npz") as h:
            x[i:j] = h["x"]
            r[i:j] = h["r"]
            teacher[i:j] = h["label"]
            alt[i:j] = h["other"]
            assert np.array_equal(h["policy"], policy)
            if origin is None:
                origin = h["origin"]
            assert np.array_equal(origin, h["origin"])
    assert np.array_equal(
        r[:, 0], 2 * (np.hypot(x[:, 0], x[:, 1]) > 0.05).astype(int) + (abs(x[:, 2]) > 0.05)
    )
    assert np.all((r[:, :8:2] >= 0) & (r[:, :8:2] <= 3))
    assert np.isin(r[:, 1:8:2], [0, 1]).all() and np.isin(r[:, 8], [0, 1]).all()
    options = {}
    if s == 0:
        options["teacher"] = teacher
    if s == 4:
        options["other"] = alt
    if s == 3:
        p = policy[r[:K, 0:8:2]]
        product = np.where(r[:K, 1:8:2], p, 1 - p).prod(1)
        threshold = np.r_[0.0, np.geomspace(0.2**4, 1.0, K)[:-1]]
        options["bits"] = product > threshold
        np.savez(OUT / "complete_products.npz", product=product)
    np.savez_compressed(OUT / (label + ".npz"), x=x, r=r, **options)
    print(label, "records saved", round(time.monotonic() - start, 2), flush=True)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=6)
    cli.add_argument("--cache", type=Path, default=None)
    args = cli.parse_args()
    import tempfile

    with tempfile.TemporaryDirectory() as t:
        cache = args.cache or Path(t)
        cache.mkdir(exist_ok=True, parents=True)
        stamp = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        guard = cache / "collector.sha256"
        if guard.exists():
            assert guard.read_text() == stamp
        guard.write_text(stamp)
        t0 = time.monotonic()
        collect(0, np.full(4, 0.5), args.jobs, cache)
        controller = imitation()
        for i in [1, 2, 3, 4]:
            collect(i, controller, args.jobs, cache)
        print("collection complete", round(time.monotonic() - t0, 2), flush=True)


if __name__ == "__main__":
    main()
