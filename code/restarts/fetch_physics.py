"""Simulate FetchPush trajectories under different push strengths and commands."""

from pathlib import Path
import argparse
import numpy as np
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "restarts"
OUT.mkdir(exist_ok=True, parents=True)
N = 8192
SEED = 1831100
SPLIT = {"train": slice(0, 2048), "pilot": slice(2048, 4096), "test": slice(4096, N)}
LO = np.array([0.101, -0.012, 0.095])
HI = np.array([0.119, 0.012, 0.135])
STRENGTHS = np.linspace(0.34, 0.66, 9)
COMMAND = np.array([-0.12, 0.33])
CUT = 0.05
TOL = 0.05
SCENES = np.random.default_rng(SEED).uniform(LO, HI, (N, 3))


def initialize():
    import gymnasium as gym
    import gymnasium_robotics as robotics
    import mujoco

    assert (gym.__version__, robotics.__version__, mujoco.__version__) == (
        "1.4.0",
        "1.4.2",
        "3.3.7",
    )
    gym.register_envs(robotics)
    env = gym.make("FetchPush-v4").unwrapped
    assert abs(env.dt - 0.04) < 1.0e-8 and env.distance_threshold == TOL
    return env, mujoco


def launch(env, sim, scene, speed, cmd):
    env.reset(seed=3)
    obj = env.data.joint("object0:joint").qpos
    obj[:2] = env.initial_gripper_xpos[:2] + scene[:2]
    start = obj[:3].copy()
    goal = start + np.array([scene[2], 0.0, 0.0])
    env.goal = goal
    sim.mj_forward(env.model, env.data)
    mid = None
    for t in range(15):
        if t == 8 and callable(cmd):
            assert mid is not None
            cmd = cmd(int(mid[0] >= CUT))
        u = speed if t < 8 else (cmd if t < 12 else 0.0)
        obs, r, term, trunc, info = env.step(np.array([u, 0.0, 0.0, 0.0]))
        assert not term and not trunc
        if t == 7:
            mid = obs["achieved_goal"].copy() - start
    end = obs["achieved_goal"] - start
    dist = np.linalg.norm(obs["achieved_goal"] - goal)
    assert info["is_success"] == (dist < TOL) and r == -(float(dist > TOL))
    return np.r_[mid, end, dist]


def generate(env, sim, i):
    x = np.array([[launch(env, sim, SCENES[i], s, c) for c in COMMAND] for s in STRENGTHS])
    assert (x[:, 0, :3] == x[:, 1, :3]).all() and np.isfinite(x).all()
    return x


def build_shard(k, total, count):
    env, sim = initialize()
    indices = np.arange(k, count, total)
    bank = []
    start = time.monotonic()
    for j, i in enumerate(indices):
        bank.append(generate(env, sim, i))
        if j % 100 == 0:
            print("block", k, j, "of", len(indices), round(time.monotonic() - start, 2), flush=True)
    env.close()
    np.savez_compressed(OUT / f"part-{count}-{total}-{k}.npz", idx=indices, data=np.stack(bank))


def complete(total, count, checks):
    data = np.empty((count, len(STRENGTHS), len(COMMAND), 7))
    seen = np.zeros(count)
    for k in range(total):
        f = np.load(OUT / f"part-{count}-{total}-{k}.npz")
        data[f["idx"]] = f["data"]
        seen[f["idx"]] += 1
    assert (seen == 1).all() and np.isfinite(data).all()
    if checks:
        env, sim = initialize()
        for i in np.linspace(count - 1, 0, checks, dtype=int):
            assert np.max(abs(data[i] - generate(env, sim, i))) < 1.0e-10
        env.close()
    print(count, "scenes,", count * 18, "traces,", checks * 18, "checked twice", flush=True)
    print("early progress", np.mean(data[:, :, 0, 0] >= CUT, axis=0))
    print("success", np.mean(data[:, :, :, 6] < TOL, axis=0))
    np.savez_compressed(
        OUT / f"fetch-{count}.npz",
        X=SCENES[:count],
        mid=data[:, :, 0, :3],
        final=data[:, :, :, 3:6],
        dist=data[:, :, :, 6],
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--blocks", type=int, default=6)
    cli.add_argument("--part", type=int, default=-1)
    cli.add_argument("--count", type=int, default=N)
    args = cli.parse_args()
    if args.part == -1:
        complete(args.blocks, args.count, min(12, args.count))
    else:
        build_shard(args.part, args.blocks, args.count)
