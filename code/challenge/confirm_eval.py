"""Compare pilot sizes and independent repeats at a fixed total run budget."""

from confirm_data import *
from recoding import rowmethods
from fresh_eval import fit_ensemble
from fit_push import rows, features as _old_features
from fresh_scene import features
from scores import score, exactmean, lcb
from frontier import solve, joint, Y
from scipy.stats import t
import pandas as pd

METHODS = ["R", "C", "pair", "original", "clipped", "row", "np", "match", "known", "clone"]


def candidate(x):
    import torch
    from torch import nn

    ans = []
    torch.set_num_threads(1)
    for j in range(3):
        net = nn.Sequential(
            nn.Linear(3, 48), nn.SiLU(), nn.Linear(48, 48), nn.SiLU(), nn.Linear(48, 7)
        )
        pars = np.load(STUDY / f"candidate-{j}.npz")
        net.load_state_dict({k: torch.from_numpy(v) for k, v in pars.items()})
        net.eval()
        with torch.inference_mode():
            y = net(torch.as_tensor(features(x), dtype=torch.float32)).numpy().astype(float)
        ans.append(rows(y)[0])
    return np.mean(ans, axis=0)


def table_one(pilot, policy, q):
    obs = joint(pilot, policy)
    f, g = map(np.asarray, zip(*(solve(z, w)[2:4] for z, w in zip(obs, q))))
    return f, g


def known_or_clone(q, f, pi):
    qv = (q * f).sum(-1)
    return ((1.0 - pi) * qv[:, :, 0] + pi * qv[:, :, 1]).sum(1)


def one(j):
    start = monotonic()
    data = CACHE / "data.npz"
    if data.exists():
        with np.load(data) as a:
            x, u, prop, match = [a[k][j] for k in ["x", "obs", "prop", "match"]]
    else:
        x, u, prop, match = group(j)
    ref = np.load(STUDY / "bank.npz")
    xr = ref["r"]
    pi0 = strategies(xr)
    z0 = joint(ref["k"], pi0)
    ix = len(xr)
    q0 = candidate(np.vstack([xr, x]))
    assert np.max(abs(q0[:ix] - np.load(STUDY / "fixed.npz")["q"][:ix])) < 2.0e-6
    rows_out = []
    for m in PILOTS:
        n = N - m
        a = u[:m, 0]
        xv = x[m:]
        val = u[m:, 0]
        issued = prop[m:]
        at = np.arange(n)
        pi = strategies(xv)
        prob1 = np.where(A[val] == 1, issued, 1.0 - issued)

        logged = np.tile(prob1[:, None], (1, 2))
        q = np.concatenate([q0[:ix], q0[ix + m :]])
        xt = np.vstack([xr, xv])
        r, gamma = fit_ensemble(x[:m], O[a], A[a], Y[a], xt, SEED + 9700 + j)

        R, C = table_one(r, gamma, q)
        G, V, _, floor = score(r, q)
        vals = rowmethods(q, r, np.vstack([pi0, logged]), gamma)
        event = V.reshape(q.shape)
        true_d = known_or_clone(q[ix:], event[ix:], pi)
        vals["known"][ix:] = V[ix:] - true_d[:, None]
        vals["clone"] = V - known_or_clone(q, event, gamma)[:, None]
        vals.update(R=R, C=C)

        second = u[-n // 2 :, 1]
        assert (second >= 0).all() and len(second) * 2 == len(val)
        single = {k: v[ix:][at, val] for k, v in vals.items()}
        expected = {k: (v[:ix] * z0).sum(-1).mean() for k, v in vals.items()}
        single["pair"] = G[-n // 2 :][at[: n // 2], val[-n // 2 :], second]
        expected["pair"] = exactmean(G[:ix], z0).mean()
        assert expected["pair"] <= expected["known"] + 1e-9
        lower = {
            k: lcb(v, floor if k == "pair" else (-2.0 if k == "original" else -1.0))
            for k, v in single.items()
        }
        gh = gamma[ix:][at, O[val]]
        z = match[m:] + (gh**2 + (1 - gh) ** 2) - 2 * np.where(A[val] == 1, gh, 1 - gh)
        penalty = np.sqrt(0.5 * max(0.0, z.mean() + 3 * np.sqrt(np.log(40.0) / (2 * n))))
        lower["match"] = max(0.0, lcb(single["clone"], -1.0, alpha=0.025) - penalty)
        single["match"] = single["clone"] - np.sqrt(0.5 * max(0.0, z.mean()))
        poploss = (((gamma[:ix] - pi0) ** 2) * ref["k"][:, :, 0, :].sum(-1)).sum(-1).mean()
        expected["match"] = expected["clone"] - np.sqrt(poploss)
        assert set(lower) == set(METHODS)
        for k in METHODS:
            rows_out.append(
                dict(
                    pilot=j,
                    fit=m,
                    validation=n,
                    method=k,
                    reference=expected[k],
                    raw=np.mean(single[k]),
                    lower=lower[k],
                    reject=int(lower[k] > 0.05),
                )
            )
    pd.DataFrame(rows_out).to_csv(CACHE / f"analysis-{j}.csv", index=False)
    return j, round(monotonic() - start, 2)


def finalize():
    d = pd.concat(
        [pd.read_csv(CACHE / f"analysis-{j}.csv") for j in range(GROUPS)], ignore_index=True
    )
    assert len(d) == GROUPS * len(METHODS) * len(PILOTS) and (d.fit + d.validation == N).all()
    d.to_csv(OUT / "confirmation.csv", index=False)
    summary = d.groupby(["fit", "method"]).agg(
        ref=("reference", "mean"),
        score=("raw", "mean"),
        mean=("lower", "mean"),
        sd=("lower", "std"),
        median=("lower", "median"),
        reject=("reject", "sum"),
    )
    print(summary.round(6).to_string())
    summary.to_csv(OUT / "confirmation-summary.csv")
    table = d.pivot(index="pilot", columns=["fit", "method"], values="lower")
    comparisons = []

    def difference(a, b):
        diff = table[a] - table[b]
        ci = t.interval(0.95, len(diff) - 1, loc=diff.mean(), scale=diff.sem())
        comparisons.append(
            dict(
                fitA=a[0],
                methodA=a[1],
                fitB=b[0],
                methodB=b[1],
                mean=diff.mean(),
                lo=ci[0],
                hi=ci[1],
                win=(diff > 0.0).sum(),
                tie=(diff == 0.0).sum(),
            )
        )

    for m in PILOTS:
        for k, r in [
            ("np", "original"),
            ("pair", "C"),
            ("np", "known"),
            ("np", "C"),
            ("np", "row"),
        ]:
            difference((m, k), (m, r))
    for k in ("C", "pair", "original", "np", "known"):
        difference((PILOTS[1], k), (PILOTS[0], k))
    comp = pd.DataFrame(comparisons)
    comp.to_csv(OUT / "confirmation-differences.csv", index=False)
    print(comp.round(6).to_string(index=False))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--resume", action="store_true")
    cli.add_argument("--available", action="store_true")
    args = cli.parse_args()
    todo = []
    for j in range(GROUPS):
        if args.resume and (CACHE / f"analysis-{j}.csv").exists():
            continue
        if (
            not args.available
            or (CACHE / "data.npz").exists()
            or all((CACHE / f"piece-{j}-{k}.npy").exists() for k in range(SHARDS))
        ):
            todo.append(j)
    print("running", todo, flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for k, v in pool.map(one, todo):
            print("finished group", k, "in", v, flush=True)
    if all((CACHE / f"analysis-{j}.csv").exists() for j in range(GROUPS)):
        finalize()
