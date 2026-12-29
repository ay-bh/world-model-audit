"""Run the one-bit audit in isolation, then compare it with other forms of access."""

from offset_eval import lp_safe, mean_interval, candidate, known_or_clone
from frontier import joint, solve, bit, O, A, Y
from scores import lcb
from fresh_scene import strategies
from recoding import rowmethods
from bitlog import robust_row, BITS, issued_fees, knots
from fresh_eval import fit_ensemble
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from time import monotonic
import argparse, sys, shutil, subprocess
import pandas as pd
import numpy as np

HOME = Path(__file__).resolve().parents[2]
BASE = HOME / "results" / "challenge"
SRC = BASE / "single"
CACHE = SRC / "bit-only"
NR = 32768
NP = 65536
NV = 262144
DAYS = [0, -3, -4]
CHUNK = 2048
RISK = 0.025
SECOND = 0.05 / 48.0


def run_isolated():
    CACHE.mkdir(parents=True, exist_ok=True)
    files = [
        SRC / "ordinary.npz",
        Path(__file__).with_name("only_bit.py"),
        *((HOME / "results" / "restarts" / "fresh").glob("candidate-*.npz")),
    ]
    assert len(files) == 5
    for item in files:
        shutil.copy2(item, CACHE / item.name)
    allowed = {"ordinary.npz", "only_bit.py", *(f"candidate-{i}.npz" for i in range(3))}
    prior = {"single-model.npy", "bit-only.csv", *(f"single-fit-{i}.npz" for i in range(3))}
    assert set(f.name for f in CACHE.iterdir()).issubset(allowed | prior)
    subprocess.run([sys.executable, "-I", "-B", "only_bit.py", "--cache"], cwd=CACHE, check=True)
    shutil.copy2(CACHE / "bit-only.csv", BASE / "bit-only.csv")


def reference(work):
    d, i = work
    sl = slice(i * CHUNK, (i + 1) * CHUNK)
    ref = np.load(SRC / "reference.npz")
    x = ref["x"][sl]
    arr = ref["law"][sl]
    k = (
        np.einsum("nso,nsay->noay", np.eye(2)[arr[:, :, 0, 0]], np.eye(2)[arr[:, :, :, d + 1]])
        / 9.0
    )
    q = candidate(x)
    pi = strategies(x)
    z = joint(k, pi)
    v = abs(z - joint(q, pi)).sum(1) / 2.0
    r, cl, cu, _ = map(np.array, zip(*(lp_safe(zz, qq) for zz, qq in zip(z, q))))
    assert np.min(cl - r) > -2.0e-6 and np.max(cu - v) < 2.0e-6
    np.savez(SRC / f"refval-{d}-{i}.npz", v=v, r=r, cl=cl, cu=cu)
    return work


def ordinary(work):
    d, b = work
    sl = slice(b * CHUNK, (b + 1) * CHUNK)
    f = np.load(CACHE / f"single-fit-{d}.npz")
    p = f["p"][sl]
    g = f["gamma"][sl]
    q = np.load(CACHE / "single-model.npy", mmap_mode="r")[sl]
    rows = np.load(SRC / "ordinary.npz")["records"][NP:][sl]
    leaf = 4 * rows[:, 0] + 2 * rows[:, 1] + rows[:, 2 + d]
    out = np.zeros((len(rows), 2))
    for i, (zz, qq) in enumerate(zip(joint(p, g), q)):
        _, _, a, c, _ = solve(zz, qq)
        out[i] = a[leaf[i]], c[leaf[i]]
    np.save(SRC / f"plain-{d}-{b}.npy", out)
    return work


def logged(d):
    a = np.load(SRC / "ordinary.npz")
    rows = a["records"][NP:].astype(int)
    x = a["x"][NP:]
    law = np.load(SRC / "comparators.npz")
    prop = law["issued"]
    r = law["prob1"]
    pilot = np.load(CACHE / f"single-fit-{d}.npz")
    p = pilot["p"]
    gamma = pilot["gamma"]
    q = np.load(CACHE / "single-model.npy")
    o, j, y = rows[:, 0], rows[:, 1], rows[:, 2 + d]
    assert np.array_equal(a["bit"], prop > knots(NV, "universal")[:-1])
    ix = np.arange(NV)
    assert np.allclose(r, strategies(x)[ix, o], atol=1.0e-12, rtol=0.0)
    assert np.array_equal(prop, np.where(j == 1, r, 1.0 - r))

    train = a["records"][:NP].astype(int)
    fit, pol = fit_ensemble(
        a["x"][:NP], train[:, 0], train[:, 1], train[:, 2 + d], x, 37081095 + 290
    )
    assert abs(fit - p).max() < 1.0e-8 and abs(gamma - pol).max() < 1.0e-8
    assert np.max(abs(q - candidate(x))) < 1.0e-7
    ev = (p > q).astype(float)
    price = known_or_clone(q, ev, gamma)
    guess = np.where(j, gamma[ix, o], 1 - gamma[ix, o])
    s, floor = issued_fees(
        a["bit"], knots(NV, "universal"), guess, ev[ix, o, j, y], price, 1.0 / NV
    )
    assert np.max(abs(s - pilot["s"])) < 1.0e-8
    vals = {"scheduled": s}
    forbidden = np.broadcast_to(r[:, None], (NV, 2))
    for name, g in rowmethods(q, p, forbidden, gamma).items():
        if name in ("np", "clipped"):
            vals[name] = g[ix, 4 * o + 2 * j + y]
    qq = q[ix, o] / q[ix, o, 0, :].sum(-1)[:, None, None]
    pp = p[ix, o] / p[ix, o, 0, :].sum(-1)[:, None, None]
    local = (bit(gamma[ix, o]) * (qq * ev[ix, o]).sum(-1)).sum(1)
    for b in BITS:
        code = np.minimum(np.floor(r * 2**b).astype(int), 2**b - 1)
        g, _ = robust_row(qq, pp, local, code / 2**b, (code + 1.0) / 2**b)
        vals["fixed" + str(b)] = g[ix, j, y] - price
    np.savez(SRC / f"comparisons-{d}.npz", floor=floor, **vals)
    return d


def conf(x, a):
    beta = np.log(2.0 / a)
    add = np.sqrt(2.0 * x.var(ddof=1) * beta / NR) + 7 * beta / (3 * (NR - 1)) + 1.0e-7
    return np.clip([x.mean() - add, x.mean() + add], 0.0, 1.0)


def summarize():
    bdf = pd.read_csv(BASE / "bit-only.csv")
    ref, rows = [], []
    for d in range(3):
        f = [np.load(SRC / f"refval-{d}-{j}.npz") for j in range(NR // CHUNK)]
        rr = {name: np.hstack([it[name] for it in f]) for name in ("r", "cl", "cu", "v")}
        assert np.max(rr["cu"] - rr["cl"]) < 3.0e-6
        for k, x in rr.items():
            lo, hi = conf(x, RISK)
            sl, sh = conf(x, SECOND)
            ref.append(
                dict(
                    shift_cm=DAYS[d],
                    name=k,
                    n=NR,
                    mean=x.mean(),
                    se=x.std(ddof=1) / np.sqrt(NR),
                    lo=lo,
                    hi=hi,
                    all_lo=sl,
                    all_hi=sh,
                )
            )
        comp = dict(np.load(SRC / f"comparisons-{d}.npz"))
        floor = comp.pop("floor").item()
        orig = np.vstack([np.load(SRC / f"plain-{d}-{k}.npy") for k in range(NV // CHUNK)])
        comp.update(R=orig[:, 0], C=orig[:, 1])
        for name, x in comp.items():
            B = floor if name == "scheduled" else -1.0
            lower = max(0.0, lcb(x, B, RISK) - 1.0e-7)
            lower_all = max(0.0, lcb(x, B, SECOND) - 1.0e-7)
            up = conf(rr["cu"], RISK)[1]
            up_all = conf(rr["cu"], SECOND)[1]
            if name == "scheduled":
                assert (
                    abs(bdf.iloc[d].lower - lower) < 1.0e-8
                    and abs(bdf.iloc[d].simultaneous - lower_all) < 1.0e-8
                )
            rows.append(
                dict(
                    shift_cm=DAYS[d],
                    method=name,
                    n=len(x),
                    pilot=NP,
                    mean=x.mean(),
                    se=x.std(ddof=1) / np.sqrt(NV),
                    lower=lower,
                    risk=RISK,
                    upper=up,
                    difference=lower - up,
                    all_lower=lower_all,
                    all_upper=up_all,
                    all_difference=lower_all - up_all,
                )
            )
    refdf = pd.DataFrame(ref)
    ans = pd.DataFrame(rows)
    assert len(rows) + len(ref) <= 48
    refdf.to_csv(BASE / "single-reference.csv", index=False)
    ans.to_csv(BASE / "single-scores.csv", index=False)
    print(refdf.round(6).to_string(index=False))
    print(ans.round(6).to_string(index=False))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument(
        "--stage",
        choices=["all", "bit", "reference", "ordinary", "logged", "summarize"],
        default="all",
    )
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    start = monotonic()

    def use(stage):
        return args.stage in (stage, "all")

    if use("bit"):
        run_isolated()
    if use("logged"):
        for d in range(3):
            print("checking exact probabilities", d, flush=True)
            logged(d)
    for name, func, count in [("reference", reference, NR), ("ordinary", ordinary, NV)]:
        if use(name):
            tasks = []
            for d in range(3):
                for i in range(count // CHUNK):
                    path = SRC / (
                        f"refval-{d}-{i}.npz" if name == "reference" else f"plain-{d}-{i}.npy"
                    )
                    if not args.resume or not path.exists():
                        tasks.append((d, i))
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:
                for ix, v in enumerate(pool.map(func, tasks)):
                    if (ix + 1) % 12 == 0:
                        print(
                            name,
                            ix + 1,
                            "/",
                            len(tasks),
                            v,
                            round(monotonic() - start, 1),
                            flush=True,
                        )
    if use("summarize"):
        summarize()
