"""Compare trajectory error under feedback and replay of recorded robot commands."""

import argparse
import numpy as np
from scipy.special import xlogy
from backend import save
from segments import read, TASKS, OUT
from history_tree import (
    J,
    H,
    R,
    A,
    K,
    histories,
    empirical,
    frequencies,
    behavior,
    joint,
    tv,
    fit_pilot,
)


def replay_terms(x, w):
    h, y, _ = histories(x)
    p, mu, a = empirical(x, w)

    action = (x // 2) @ (A ** np.arange(J - 1, -1, -1))
    marginal = np.bincount(action, weights=w)[action]
    tape = marginal / np.prod(mu[h], 1)

    def ratio(q):
        return np.prod(np.where(y, q[h], 1.0 - q[h]) / np.where(y, p[h], 1.0 - p[h]), axis=1)

    def kl(r):
        return -w @ np.log(r)

    def error(r):
        return w @ np.maximum(0.0, 1.0 - r)

    return p, mu, tape, ratio, kl, error


def partial(tape, weight, length):
    word = (tape[:, 1 : 1 + length] // 2) @ (A ** np.arange(length - 1, -1, -1))
    data = np.zeros((A, 2, A**length))
    np.add.at(data, (tape[:, 0] // 2, tape[:, 0] % 2, word), weight)
    den = data.sum((1, 2), keepdims=True)
    adj = np.divide(
        data.sum(1, keepdims=True) * data.sum(2, keepdims=True),
        den,
        out=np.zeros_like(data),
        where=den > 0,
    )
    return data, adj


def results(task):
    x, ep, w = read(task, "test")
    tr, _, wt = read(task, "train")
    pilot, _, wp = read(task, "pilot")
    p, mu, tape, ratio, kl, error = replay_terms(x, w)
    models = np.load(OUT / f"{task}-models.npz")
    r = histories(x)[0]
    zz = np.ones(len(x))
    policies = [behavior(frequencies(pilot, wp * len(pilot))[0], d) for d in (1, 2, 4)]
    clone = [np.prod(b[r] / mu[r], axis=1) for b in policies]
    measures = {}
    for j in range(1, J):
        u, z = partial(tr, wt, j)
        a, b = partial(x, w, j)
        value = (a - b)[u > z].sum()
        cap = np.maximum(a - b, 0.0).sum()
        assert value <= cap + 1.0e-9 and cap <= error(tape) + 1.0e-9
        measures[f"held{j}"] = value
        measures[f"cap{j}"] = cap
    jointP = joint(p, mu)
    for tag, q in [("exact", p), *zip(models["name"], models["q"])]:
        v = ratio(q)
        assert np.isclose(error(v), tv(jointP, joint(q, mu)), atol=1.0e-10)
        assert np.isclose(kl(tape * v), kl(v) + kl(tape))
        for z, policy in zip(clone, policies):
            assert np.isclose(error(z * v), tv(jointP, joint(q, policy)), atol=1.0e-10)
        yield dict(
            task=task,
            model=tag,
            valid=error(v),
            replay=error(tape * v),
            kl=kl(v),
            kl_replay=kl(tape * v),
            feedback=kl(tape),
            clone1=error(clone[0] * v),
            clone2=error(clone[1] * v),
            clone4=error(clone[2] * v),
            **measures,
        )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("task", choices=list(TASKS), nargs="+")
    args = cli.parse_args()
    for task in args.task:
        records = list(results(task))
        print(task, records[0], flush=True)
        save(records, OUT / f"{task}-feedback.csv")
