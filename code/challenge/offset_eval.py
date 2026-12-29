"""Compare FetchPush audit bounds with reference estimates under a sensor shift."""

from offset_data import *
import pandas as pd
from frontier import T, MASK, models, safe, solve, joint
from confirm_eval import candidate, known_or_clone
from recoding import rowmethods
from fresh_eval import fit_ensemble
from scores import lcb, score, exactmean
import shutil

RISK = 0.025
GUARD = 1.0e-7
CHUNK = 2048


def lp_safe(z, q):
    r, c, f, g, a = solve(z, q)
    w = models(q)
    g -= max(0.0, safe(g, w))
    assert safe(g, w) < 1.0e-10
    a = np.maximum(0.0, a) * MASK
    frac = np.divide(a, a.sum(0), out=MASK.astype(float) / MASK.sum(0), where=a.sum(0) > 0.0)
    a = frac * z
    assert np.max(abs(a.sum(0) - z)) < 1.0e-10 and not a[~MASK].any()
    cu = abs(a - a.sum(1, keepdims=True) * w).sum() / 2.0
    cl = max(0.0, z @ g)
    assert cl <= cu + 1.0e-9 and cu - cl < 3.0e-6
    return r, cl, cu, g


def mean_interval(x):
    assert x.min() >= -1.0e-12 and x.max() <= 1.0 + 1.0e-12
    n = len(x)
    a = np.log(2.0 / RISK)
    inc = np.sqrt(2.0 * np.var(x, ddof=1) * a / n) + 7.0 * a / (3.0 * (n - 1)) + GUARD
    return x.mean(), x.std(ddof=1) / np.sqrt(n), max(0.0, x.mean() - inc), min(1.0, x.mean() + inc)


def bank(which):
    data = np.load(CACHE / "data.npz")
    return data["r"], data["data"], data["x"], data["obs"][:, :, which], data["prop"]


def kernel(data, which):
    w = np.eye(2)[data[:, :, 0, 0]]
    y = np.eye(2)[data[:, :, :, 1 + which]]
    k = np.einsum("nso,nsay->noay", w, y) / 9.0
    assert np.max(abs(k.sum((1, 3)) - 1.0)) < 1.0e-12
    return k


def reference(work):
    d, block = work
    st = monotonic()
    sl = slice(block * CHUNK, (block + 1) * CHUNK)
    if (CACHE / "data.npz").exists():
        r, truth, *_ = bank(d)
    else:
        r = design()[0]
        truth = np.full((NR, 9, 2, 3), -1, np.int8)
        for k in range(SHARDS):
            truth[k::SHARDS] = np.load(CACHE / f"ref-{k}.npy")
        assert truth.min() >= 0
    z = joint(kernel(truth[sl], d), strategies(r[sl]))
    q = candidate(r[sl])
    v = abs(z - joint(q, strategies(r[sl]))).sum(-1) / 2
    rr, cl, cu, _ = map(np.array, zip(*(lp_safe(zz, qq) for zz, qq in zip(z, q))))
    assert np.all(cl + GUARD >= rr) and np.max(cu - v) < 1.0e-6
    np.savez(CACHE / f"reference-{d}-{block}.npz", v=v, r=rr, cl=cl, cu=cu, q=q)
    return "reference", d, block, round(monotonic() - st, 1)


def ref_values(d):
    chunks = [np.load(CACHE / f"reference-{d}-{b}.npz") for b in range(NR // CHUNK)]
    return {k: np.concatenate([x[k] for x in chunks]) for k in ("v", "r", "cl", "cu", "q")}


def fitted(d):
    st = monotonic()
    r, truth, x, v, prop = bank(d)
    train = v[:NP, 0]
    y = np.vstack([r, x[NP:]])
    ph, gamma = fit_ensemble(x[:NP], O[train], A[train], Y[train], y, SEED + 290)
    q = candidate(y)
    assert np.max(abs(q[:NR] - ref_values(d)["q"])) < 1.0e-6
    np.savez(CACHE / f"pilot-{d}.npz", p=ph, gamma=gamma, q=q)
    return d, round(monotonic() - st, 1)


def direct(work):
    d, b = work
    st = monotonic()
    r, truth, x, v, prop = bank(d)
    n = CHUNK
    assert len(x) == NP + NV
    arr = slice(b * n, (b + 1) * n)
    pilot = np.load(CACHE / f"pilot-{d}.npz")
    p, gamma, q = [pilot[k][arr] for k in ("p", "gamma", "q")]
    z = joint(p, gamma)
    G, event, _, floor = score(p, q)
    obs = b * n >= NR
    if obs:
        i = b * n - NR
        idx = slice(NP + i, NP + i + n)
        mask = v[idx, 0]
        rule = np.where(A[mask], prop[idx], 1 - prop[idx])

        # Only the reached action row is available. Repeat it to keep the array shape.
        available = np.broadcast_to(rule[:, None], (n, 2))
        values = rowmethods(q, p, available, gamma)
        del values["known"]

        pi = strategies(x[idx])
        values["known"] = event - known_or_clone(q, event.reshape(-1, 2, 2, 2), pi)[:, None]
        assert np.max(abs(rule - pi[np.arange(n), O[mask]])) < 1.0e-13
    else:
        z0 = joint(kernel(truth[arr], d), strategies(r[arr]))
        values = rowmethods(q, p, strategies(r[arr]), gamma)
    f, g = map(np.array, zip(*(solve(z0i, qi)[2:4] for z0i, qi in zip(z, q))))
    values.update(C=g, R=f)
    if obs:
        s = {k: y[np.arange(n), mask] for k, y in values.items()}
        if i >= NV // 2:
            second = v[idx, 1]
            assert second.min() >= 0
            s["pair"] = G[np.arange(n), mask, second]
    else:
        s = {k: (a * z0).sum(-1) for k, a in values.items()}
        s["pair"] = exactmean(G, z0)
        true = ref_values(d)["v"][arr]
        for k, y in s.items():
            assert np.max(y - true) < 2.0e-6, (k, np.max(y - true))
    np.savez(CACHE / f"value-{d}-{b}.npz", floor=floor, **s)
    return "scores", d, b, round(monotonic() - st, 1)


def summarize():
    refs, obs = [], []
    for d in range(2):
        law = ref_values(d)
        assert len(law["v"]) == NR
        for metric, k in [("R", "r"), ("C_lower", "cl"), ("C_upper", "cu"), ("V", "v")]:
            mu, se, lo, hi = mean_interval(np.clip(law[k], 0.0, 1.0))
            refs.append(
                dict(
                    shift_cm=int(SHIFTS[d] * 100), metric=metric, mean=mu, se=se, lo=lo, hi=hi, n=NR
                )
            )
        U = mean_interval(np.clip(law["cu"], 0.0, 1.0))[3]
        gap = law["v"] - law["cu"]
        print(
            "case",
            d,
            "mean gap",
            gap.mean(),
            "gap se",
            gap.std(ddof=1) / np.sqrt(len(gap)),
            "duality gap",
            abs(law["cl"] - law["cu"]).max(),
            flush=True,
        )
        files = [dict(np.load(CACHE / f"value-{d}-{b}.npz")) for b in range((NR + NV) // CHUNK)]
        for name in ["R", "C", "pair", "original", "clipped", "row", "np", "known"]:
            ref = np.concatenate([it[name] for it in files[: NR // CHUNK]])
            xx = np.concatenate([it[name] for it in files[NR // CHUNK :] if name in it])
            assert len(xx) == (NV // 2 if name == "pair" else NV)
            floor = (
                files[0]["floor"].item()
                if name == "pair"
                else (-2.0 if name == "original" else -1.0)
            )
            val = max(0.0, float(lcb(xx, floor, RISK)) - GUARD)
            obs.append(
                dict(
                    shift_cm=int(SHIFTS[d] * 100),
                    method=name,
                    pilot=NP,
                    trials=NV,
                    units=len(xx),
                    expected=ref.mean(),
                    raw=xx.mean(),
                    se=xx.std(ddof=1) / np.sqrt(len(xx)),
                    lower=val,
                    C_upper=U,
                    lower_minus_upper=val - U,
                    clears=int(val > U),
                    risk=RISK,
                )
            )
    for k, arr in [("reference", refs), ("scores", obs)]:
        df = pd.DataFrame(arr)
        df.to_csv(OUT / f"offset-{k}.csv", index=False)
        print(df.round(6).to_string(index=False))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument(
        "--stage", choices=["reference", "pilot", "score", "summarize", "all"], default="all"
    )
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    assert all(a % CHUNK == 0 for a in (NV // 2, NR))

    def run_if(k):
        return args.stage in (k, "all")

    for kind, func, jobs in [
        ("reference", reference, [(d, b) for d in range(2) for b in range(NR // CHUNK)]),
        ("pilot", fitted, [0, 1]),
        ("score", direct, [(d, b) for d in range(2) for b in range((NR + NV) // CHUNK)]),
    ]:
        if run_if(kind):
            todo = []
            for job in jobs:
                if kind == "pilot":
                    fn = f"pilot-{job}.npz"
                else:
                    fn = (
                        "reference" if kind == "reference" else "value"
                    ) + f"-{job[0]}-{job[1]}.npz"
                if args.resume and (CACHE / fn).exists():
                    continue
                todo.append(job)
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:
                for i, result in enumerate(pool.map(func, todo)):
                    print(i + 1, "/", len(todo), result, flush=True)
    if run_if("summarize"):
        summarize()
