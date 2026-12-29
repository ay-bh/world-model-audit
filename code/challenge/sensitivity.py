"""Check how splitting and grouping robot episodes affect the audit."""

from archives import *
from segments import file_groups, load, cuts, project
from audit import mixture_lower, LAM
from prices import best_payoff, bellman_price
from scipy.special import logsumexp

STRESS = OUT / "ordered"
STRESS.mkdir(exist_ok=True, parents=True)
GRID = np.array(
    [0.25, 0.5, 0.65, 0.8, 0.9, 0.95, 0.975, 1.0, 1.025, 1.05, 1.1, 1.25, 1.5, 2.0, 4.0]
)
ALPHA = 0.05 / 432
TAU = 0.05


def project_order(task):
    for key, items in file_groups(task, ordered=True):
        raw = [load(i, f) for i, f in items]
        if key == "train":
            par = cuts(raw)
        split = [project(v, *par)[0] for v in raw]
        np.savez_compressed(
            STRESS / f"{task}-{key}.npz",
            tape=np.vstack(split),
            ep=np.repeat([i for i, _ in items], list(map(len, split))),
            scale=par[0],
            action=par[1],
            response=par[2],
        )


def split(task, tag, source):
    d = np.load((STRESS if source == "ordered" else INPUT) / f"{task}-{tag}.npz")
    ids, e, n = np.unique(d["ep"], return_inverse=True, return_counts=True)
    return d["tape"].astype(np.int32), ids, e, 1 / (len(ids) * n[e])


def predictable_lower(s, testmean, risk):
    assert (s >= 0.0).all() and (s <= 1.0 + 1e-10).all()
    assert testmean > 0
    num = (1.0 - LAM[:, None]) + LAM[:, None] * s / testmean
    with np.errstate(divide="ignore"):
        nlogs = np.log(num).sum(1)
    lo, hi = 0.0, 1.0
    for _ in range(52):
        mid = (lo + hi) / 2
        r = nlogs - len(s) * np.log(1.0 - LAM + LAM * mid / testmean)
        if logsumexp(r) >= np.log(len(LAM) / risk):
            lo = mid
        else:
            hi = mid
    return lo


def stats(s, ids, b, c):
    _, ix, ns = np.unique(ids // b, return_inverse=True, return_counts=True)
    factor = ns.max() / ns.mean()
    t = np.bincount(ix, weights=s) / ns.max()
    bp = (c + TAU) / factor
    gain = t.mean() * factor - c
    assert abs(gain - (s.mean() - c)) < 1e-9
    m1 = mixture_lower(t, ALPHA) * factor - c
    l = predictable_lower(t, bp, ALPHA) * factor - c
    assert (m1 > TAU) == (l > TAU)
    u = predictable_lower(t, bp, 0.05) * factor - c
    return dict(
        block=b,
        units=len(t),
        gain=gain,
        conventional=max(m1, 0.0),
        conditional=max(l, 0.0),
        individual=max(u, 0.0),
        crosses=int(l > TAU),
    )


def pilot_scores(t, p, q, mu, x, w):
    h, y, idx = histories(t)
    f, c, g = best_payoff(p, q, mu)
    yield "tree", f[idx], c, np.nan

    def step(a):
        hv, obs, _ = histories(a)
        val = q[hv]
        return 0.5 + 0.5 * np.sign(p[hv] - val) * (obs - val) / np.maximum(val, 1.0 - val)

    a = step(t)
    imax = int(np.argmax(w @ step(x)))
    yield "frame-mean", a.mean(1), 0.5, np.nan
    yield "frame-selected", a[:, imax], 0.5, float(imax + 1)

    ll = np.log(joint(p, mu)) - np.log(joint(q, mu))
    z = joint(p, mu)
    best = -np.inf
    for threshold in GRID:
        f = (ll > np.log(threshold)).astype(float)
        c = bellman_price(f, q)[0]
        gain = z @ f - c
        if gain > best:
            best = gain
            opt = f[idx], c, threshold
    yield "ratio", *opt


def adjacent(ids, s):
    mask = np.diff(ids) == 1
    if not mask.any() or np.std(s) == 0:
        return 0, np.nan, np.nan
    x = (s - s.mean()) / s.std()
    rng = np.random.default_rng(999)
    null = rng.permuted(np.broadcast_to(x, (9999, len(s))), axis=1)
    cov = lambda z: (z[..., 1:] * z[..., :-1])[..., mask].mean(-1)
    r = cov(x)
    return int(mask.sum()), r, (1 + np.sum(cov(null) >= r)) / 10000.0


def one(arg):
    task, remake = arg
    if remake:
        project_order(task)
    rows = []
    prev = pd.read_csv(INPUT / "direct-held-out.csv")
    for regime in ["hash", "ordered"]:
        tr, train_ids, _, _ = split(task, "train", regime)
        x, pid, _, w = split(task, "pilot", regime)
        t, tid, ep, wt = split(task, "test", regime)
        assert len(np.unique(np.r_[train_ids, pid, tid])) == len(train_ids) + len(pid) + len(tid)
        if regime == "ordered":
            assert max(train_ids) < min(pid) <= max(pid) < min(tid)
        a, b = frequencies(tr)
        c, d = frequencies(x, w * len(x))
        p, mu = hierarchy(c, d, 4), behavior(c, 4)
        for depth in [1, 4]:
            q = hierarchy(a, b, depth)
            for label, vals, cost, choice in pilot_scores(t, p, q, mu, x, w):
                s = np.bincount(ep, weights=vals) / np.bincount(ep)
                assert min(s) > -1e-12 and max(s) < 1 + 1e-12
                n, cov, permutation = adjacent(tid, s) if label == "tree" else (0, np.nan, np.nan)
                for size in [1, 5, 10]:
                    row = stats(s, tid, size, cost)
                    if label == "tree" and regime == "hash" and size == 1:
                        model = "lag" + str(depth)
                        prior = prev.query(
                            "task==@task and model==@model and design=='depth4'"
                        ).iloc[0]
                        assert abs(prior.simultaneous - row["conventional"]) < 1e-8
                        assert abs(prior.observed_gain - row["gain"]) < 1e-8
                    rows.append(
                        dict(
                            task=task,
                            split=regime,
                            depth=depth,
                            method=label,
                            n=len(tid),
                            price=cost,
                            choice=choice,
                            n_adj=n,
                            adj=cov,
                            order_p=permutation,
                            **row,
                        )
                    )
    return rows


if __name__ == "__main__":
    c = argparse.ArgumentParser()
    c.add_argument("--jobs", type=int, default=3)
    c.add_argument("--remake", action="store_true")
    args = c.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rows = [
            one_row for many in pool.map(one, [(k, args.remake) for k in TASKS]) for one_row in many
        ]
    d = pd.DataFrame(rows)
    assert len(d) == 432
    d.to_csv(OUT / "sensitivity.csv", index=False)
    print(d.groupby(["split", "depth", "method", "block"]).crosses.sum().unstack().to_string())
    print(
        d.query("split=='hash' and block==1 and depth==1 and method=='tree'")[
            ["task", "adj", "order_p", "conventional", "conditional"]
        ]
        .round(4)
        .to_string(index=False)
    )
