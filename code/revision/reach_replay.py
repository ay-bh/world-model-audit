"""Replay FetchReach commands to check recorded observations and outcomes."""

import numpy as np
import gymnasium as gym
import gymnasium_robotics
from pathlib import Path
from collections import Counter

gym.register_envs(gymnasium_robotics)
root = Path(__file__).resolve().parents[2] / "results/revision"
env = gym.make("FetchReach-v4")
assert not env.unwrapped.has_object and env.spec.max_episode_steps == 50


def replay(seed, actions, expected):
    obs, _ = env.reset(seed=int(seed))
    goal = obs["desired_goal"].copy()
    start = goal - obs["achieved_goal"]
    assert np.array_equal(start, expected)
    result = []
    for step in range(50):
        error = goal - obs["achieved_goal"]
        if step in (0, 12, 25, 37):
            j = len(result) // 2
            report = int(error[:2] @ error[:2] > 0.05**2) * 2 + int(abs(error[2]) > 0.05)
            result.extend([report, actions[j]])
        act = np.zeros(4)
        select = ([0, 1], [2])[actions[j]]
        act[select] = np.clip(error[select] * 2.0, -1.0, 1.0)
        obs, rew, stop, limit, detail = env.step(act)
        assert not stop and limit == (step == 49)
    hit = int(np.linalg.norm(goal - obs["achieved_goal"]) < 0.05)
    assert hit == int(detail["is_success"])
    return np.r_[result, hit]


seen = Counter()
for i, name in enumerate(["imitation", "candidate", "pilot", "validation", "reference"]):
    with np.load(root / (name + ".npz")) as arr:
        x, r = arr["x"], arr["r"]
        n = len(r)
        rng = np.random.default_rng([2026122073, i])
        seeds = rng.integers(0, 1 << 32, n, dtype=np.uint32)
        chosen = np.arange(n - 1, -1, -512)
        for j in chosen:
            actions = r[j, 1::2].copy()
            assert np.array_equal(replay(seeds[j], actions, x[j]), r[j])
            if name == "reference":
                actions[-1] = 1 - actions[-1]
                expected = r[j].copy()
                expected[7], expected[8] = actions[-1], arr["other"][j]
                assert np.array_equal(replay(seeds[j], actions, x[j]), expected)
        print(
            name,
            n,
            "distinct seeds",
            len(set(seeds)),
            "distinct starts",
            len(np.unique(x, axis=0)),
            "draws matching an earlier split",
            sum(s in seen for s in seeds),
            "replayed",
            len(chosen),
            flush=True,
        )
        seen.update(seeds)
env.close()
print("Replay complete, including both commands on selected reference starts.")
