"""Run the FetchPush budget audits, then compare them with reference estimates."""

from budget_data import ROOT, NP, NV, K, NR, knots, rule, OUT, SEED
from offset_eval import lp_safe, candidate, kernel, joint
from single_eval import DAYS
from sparse import scores, endpoints, policy_rows
from pathlib import Path
from time import monotonic
from concurrent.futures import ProcessPoolExecutor
import sys, subprocess, shutil, argparse
import numpy as np, pandas as pd

CHUNK = 1024


def folder(p):
    return ROOT / f"isolated-{p}"


def standalone(p):
    dst = folder(p)
    dst.mkdir(exist_ok=True, parents=True)
    incoming = {"ordinary.npz": ROOT / f"ordinary-{p}.npz"}
    for name in ("only_bit.py", "only_budget.py"):
        incoming[name] = Path(__file__).with_name(name)
    weights = ROOT.parents[1] / "restarts" / "fresh"
    for i in range(3):
        incoming[f"candidate-{i}.npz"] = weights / f"candidate-{i}.npz"
    extras = {"budget.csv", "budget-model.npz", *(f"budget-fit-{d}.npz" for d in range(3))}
    assert {q.name for q in dst.iterdir()} <= set(incoming) | extras
    for src in list(dst.iterdir()):
        if src.name in extras:
            src.unlink()
    for key, src in incoming.items():
        shutil.copy2(src, dst / key)
    assert {q.name for q in dst.iterdir()} == set(incoming)
    subprocess.run(
        [sys.executable, "-I", "-B", "only_budget.py", str(p), "--cache"], cwd=dst, check=True
    )
    df = pd.read_csv(dst / "budget.csv")
    assert len(df) == 90 and np.all(df.policy == p)
    return df


def check(p, df):
    rec = np.load(ROOT / f"ordinary-{p}.npz")
    x = rec["x"][NP:]
    o, a = rec["records"][NP:, :2].T.astype(int)
    i = np.arange(NV)
    pi = rule(x, p)
    issued = np.where(a, pi[i, o], 1.0 - pi[i, o])
    assert np.array_equal(rec["bit"], issued[:K] > knots()[:-1])
    model = np.load(folder(p) / "budget-model.npz")
    q = model["q"]
    assert np.max(abs(q - candidate(x))) < 1.0e-7
    for d, cm in enumerate(DAYS):
        y = rec["records"][NP:, d + 2]
        fit = np.load(folder(p) / f"budget-fit-{d}.npz")
        event = (fit["p"] > q).astype(float)
        hit = event[i, o, a, y]
        for key in ("linear", "interaction", "neural"):
            g = (fit["gamma"] if key == "neural" else model[key]).clip(0.05, 0.95)
            guess = np.where(a, g[i, o], 1.0 - g[i, o])
            pay = (q * event * policy_rows(g)[:, :, :, None]).sum((1, 2, 3))
            for k in (256, 512, 1024, 2048, 4096):
                order = np.arange(0, K, K // k)
                t = knots()[:: K // k]
                bits = issued[order] > t[:-1]
                qidx = np.r_[order, np.setdiff1d(i, order, assume_unique=True)]
                base, z, B = scores(t, bits, guess[qidx], hit[qidx], pay[qidx], 0.05)
                for r in df.loc[
                    (df.policy == p) & (df.rule == key) & (df.k == k) & (df.shift_cm == cm)
                ].itertuples():
                    l, u, b = endpoints(base, z, B + 9.0e-10, r.risk)
                    assert abs(r.lower - b) < 1.1e-7 and abs(r.penalty - u) < 1.0e-9
                    assert (
                        abs(r.base_mean - base.mean()) < 1.0e-9
                        and abs(r.debit_mean - z.mean()) < 1.0e-9
                    )
    print("Independent score check passed", p, flush=True)


def reference(work):
    p, j = work
    sl = slice(j * CHUNK, (j + 1) * CHUNK)
    src = np.load(ROOT / "reference.npz")
    x = src["x"][sl]
    law = src["law"][sl]
    pi = rule(x, p)
    q = candidate(x)
    qpi = joint(q, pi)
    prediction = (q[:, :, :, 1] * policy_rows(pi)).sum((1, 2))
    chosen = q[:, :, :, 1].argmax(-1)
    arrays = {}
    for d in range(3):
        truth = kernel(law, d)
        z = joint(truth, pi)
        v = abs(z - qpi).sum(-1) / 2.0
        rr, cl, cu, _ = map(np.array, zip(*(lp_safe(y, model) for y, model in zip(z, q))))
        assert np.min(cl - rr) > -1.0e-7 and np.min(v - cu) > -1.0e-6
        reward = truth[:, :, :, 1]
        actual = (reward * policy_rows(pi)).sum((1, 2))
        greedy = np.take_along_axis(reward, chosen[:, :, None], axis=-1).sum((1, 2))
        oracle = reward.max(-1).sum(1)
        loss = oracle - greedy
        arrays[str(d)] = np.stack([rr, cl, cu, v, prediction, actual, greedy, oracle, loss], axis=1)
    np.savez(ROOT / f"computed-{p}-{j}.npz", **arrays)
    return work


def results():
    rows = []
    for p in range(2):
        for d, cm in enumerate(DAYS):
            x = np.vstack(
                [np.load(ROOT / f"computed-{p}-{j}.npz")[str(d)] for j in range(NR // CHUNK)]
            )
            assert x.shape == (NR, 9)
            assert x.min() > -1.0e-7 and x.max() < 1 + 1.0e-7
            record = dict(policy=p, shift_cm=cm, n=NR)
            for j, key in enumerate(
                ("R", "C", "Csplit", "V", "predicted", "actual", "greedy", "oracle", "regret")
            ):
                record[key] = x[:, j].mean()
                record[key + "_se"] = x[:, j].std(ddof=1) / np.sqrt(NR)
            for label, risk in [("upper", 0.025), ("joint", 0.05 / 96)]:
                c = np.log(2.0 / risk)
                record[label] = min(
                    1.0,
                    record["Csplit"]
                    + record["Csplit_se"] * np.sqrt(2 * c)
                    + 7 * c / (3 * (NR - 1))
                    + 1.0e-7,
                )
            rows.append(record)
    df = pd.DataFrame(rows)
    df.to_csv(OUT / "budget-reference.csv", index=False)
    print(
        df[["policy", "shift_cm", "C", "V", "upper", "joint", "regret"]]
        .round(6)
        .to_string(index=False)
    )
    g = pd.read_csv(OUT / "budget-only.csv").merge(
        df[["policy", "shift_cm", "upper", "joint"]],
        on=["policy", "shift_cm"],
        validate="many_to_one",
    )
    g["difference"] = g.lower - np.where(g.risk == 0.025, g.upper, g.joint)
    g.to_csv(OUT / "budget-scores.csv", index=False)
    print(
        g.query("risk==.025 and k==4096")[
            ["policy", "shift_cm", "rule", "lower", "upper", "difference"]
        ]
        .round(6)
        .to_string(index=False)
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument(
        "--stage", choices=["all", "bit", "check", "reference", "summarize"], default="all"
    )
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()

    def use(k):
        return args.stage in ("all", k)

    st = monotonic()
    if use("bit"):
        logs = pd.concat([standalone(p) for p in range(2)], ignore_index=True)
        logs.to_csv(OUT / "budget-only.csv", index=False)
    if use("check"):
        df = pd.read_csv(OUT / "budget-only.csv")
        for p in range(2):
            check(p, df)
    if use("reference"):
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for j, a in enumerate(
                pool.map(reference, [(p, b) for p in range(2) for b in range(NR // CHUNK)])
            ):
                if j % 4 == 3:
                    print(
                        "reference",
                        j + 1,
                        "of",
                        2 * NR // CHUNK,
                        a,
                        round(monotonic() - st, 1),
                        flush=True,
                    )
    if use("summarize"):
        results()
