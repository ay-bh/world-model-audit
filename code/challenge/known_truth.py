"""Measure audit power on synthetic robot episodes with known trajectory error."""

from archives import *
from scipy.special import logit, expit
from history_tree import tv
from prices import best_payoff
from audit import mixture_lower

CACHE = OUT / "power"
CACHE.mkdir(exist_ok=True, parents=True)
SEED_POWER = 77039185
REPS = 64
BASE = K ** np.arange(J - 1, -1, -1)
ALL = np.arange(K**J, dtype=np.int32)
MOTION = np.unpackbits(np.arange(64, dtype=np.uint8)[:, None], axis=1).sum(1) >= 3
HIGH = MOTION[(((ALL[:, None] // BASE) % 2) @ (2 ** np.arange(J - 1, -1, -1)))]


def idx2tape(idx):
    return ((idx[:, None] // BASE) % K).astype(np.int32)


def cluster_shares(x, ep):
    m = (x % 2).sum(1) >= 3
    return np.bincount(ep, weights=m) / np.bincount(ep)


class Windows:
    def __init__(self, z, shares):
        self.pr = float(z[HIGH].sum())
        r0 = shares.mean()
        assert 0 < r0 < 1 and 0 < self.pr < 1
        frac = min(1.0, self.pr / r0, (1 - self.pr) / (1 - r0))
        self.cluster = np.clip(self.pr + frac * (shares - r0), 0.0, 1.0)
        assert abs(self.cluster.mean() - self.pr) < 1e-12
        self.cdf = []
        for b in (False, True):
            keep = (HIGH == b) & (z > 0)
            masses = z[keep]
            self.cdf.append((np.flatnonzero(keep), np.cumsum(masses / masses.sum())))
        self.source = z
        self.variance = np.var(self.cluster)

    def draw(self, g, ep, correlated):
        t = g.choice(self.cluster, len(np.bincount(ep)))[ep] if correlated else self.pr
        event = g.random(len(ep)) < t
        idx = np.empty(len(ep), np.int32)
        for b, (support, cdf) in enumerate(self.cdf):
            loc = event == b
            ix = np.minimum(len(support) - 1, np.searchsorted(cdf, g.random(loc.sum())))
            idx[loc] = support[ix]
        assert np.array_equal(HIGH[idx], event)
        return idx, idx2tape(idx)


def global_shift(a, b, q):
    used = a > 0
    x = logit(q[used])
    w = a[used]
    target = b.sum()
    left, right = -20.0, 20.0
    for _ in range(42):
        mid = (left + right) / 2
        if w @ expit(x + mid) < target:
            left = mid
        else:
            right = mid
    return expit(logit(q) + (left + right) / 2)


def assess(f, c, z, idx, ep):
    exact = z @ f - c
    means = np.bincount(ep, weights=f[idx]) / np.bincount(ep)
    value = means.mean() - c
    lower = max(0.0, mixture_lower(means, 0.05) - c)
    return exact, value, lower


def task_cases(job):
    task, generator = job
    start = time.monotonic()
    tr, _, _ = read(task, "train")
    x, ep, wt = read(task, "test")
    _, pi_ep, wp = read(task, "pilot")
    a, b = frequencies(tr)
    q4 = hierarchy(a, b, 4)
    q1 = hierarchy(a, b, 1)
    c, d = frequencies(x, len(x) * wt)
    mu = behavior(c, 4)
    p = {"null": q4, "transfer": hierarchy(c, d, 4), "drift": expit(logit(q4) + 0.4)}[generator]
    models = {
        "null": {"matched": q4},
        "transfer": {"history4": q4, "history1": q1},
        "drift": {"drift": q4},
    }[generator]
    z = joint(p, mu)
    truth = {}
    for label, q in models.items():
        f, price, R = best_payoff(p, q, mu)
        V = tv(z, joint(q, mu))
        assert R <= V + 1.0e-8 and abs(z @ f - price - R) < 1.0e-7
        truth[label] = V, R, f, price
    source = Windows(z, cluster_shares(x, ep))
    ans = []
    for mode in ["iid", "clustered"]:
        for i in range(REPS):
            rng = np.random.default_rng(
                [
                    SEED_POWER,
                    list(TASKS).index(task),
                    ["null", "transfer", "drift"].index(generator),
                    int(mode == "clustered"),
                    i,
                ]
            )
            _, train = source.draw(rng, pi_ep, mode == "clustered")
            idx, obs = source.draw(rng, ep, mode == "clustered")
            A0, B0 = frequencies(train, wp * len(train))
            guess = hierarchy(A0, B0, 4)
            estmu = behavior(A0, 4)
            empirical_p, empirical_mu, _ = empirical(obs, wt)
            z_emp = np.bincount(idx, weights=wt, minlength=K**J)
            for label, q in models.items():
                V, R, f0, c0 = truth[label]
                plug = tv(z_emp, joint(q, empirical_mu))
                pr = best_payoff(empirical_p, q, empirical_mu)[2]
                oracle = assess(f0, c0, z, idx, ep)
                ff, cc, _ = best_payoff(guess, q, estmu)
                fitted = assess(ff, cc, z, idx, ep)
                ph = global_shift(A0, B0, q)
                fg, cg, _ = best_payoff(ph, q, estmu)
                shift = assess(fg, cg, z, idx, ep)
                row = dict(
                    task=task,
                    setting=label,
                    mode=mode,
                    rep=i,
                    truth_V=V,
                    truth_R=R,
                    activity=source.pr,
                    between_var=source.variance if mode == "clustered" else 0.0,
                    plugin_V=plug,
                    plugin_R=pr,
                    n_pilot=len(wp),
                    n_validation=len(wt),
                )
                for name, vals in [("fitted", fitted), ("shift", shift), ("oracle", oracle)]:
                    expected, score, lower = vals
                    assert expected <= R + 1e-7
                    row.update(
                        {
                            name + "_expected": expected,
                            name + "_gain": score,
                            name + "_lower": lower,
                            name + "_reject": int(lower > 0.05),
                            name + "_over": int(lower > V + 1e-9),
                        }
                    )
                ans.append(row)
    pd.DataFrame(ans).to_csv(CACHE / f"{task}-{generator}.csv", index=False)
    return task, generator, round(time.monotonic() - start, 2)


def summarize():
    rows = pd.concat(
        [pd.read_csv(CACHE / f"{k}-{g}.csv") for k in TASKS for g in ("null", "transfer", "drift")]
    )
    assert len(rows) == 9 * 2 * 4 * REPS
    rows.to_csv(OUT / "power.csv", index=False)
    task = rows.groupby(["task", "mode", "setting"]).mean(numeric_only=True)
    task.to_csv(OUT / "power-tasks.csv")
    med = task.groupby(["mode", "setting"]).median()
    med.to_csv(OUT / "power-summary.csv")
    print(
        med[
            [
                "truth_V",
                "truth_R",
                "plugin_V",
                "plugin_R",
                "fitted_expected",
                "fitted_lower",
                "shift_expected",
                "shift_lower",
                "oracle_lower",
                "fitted_reject",
            ]
        ]
        .round(5)
        .to_string()
    )
    for k in ("fitted", "shift", "oracle"):
        print(k, "over", rows[k + "_over"].sum(), "of", len(rows))
    print(
        rows.groupby(["mode", "setting"])[["fitted_reject", "shift_reject", "oracle_reject"]].sum()
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    jobs = [
        (task, g)
        for task in TASKS
        for g in ["transfer", "null", "drift"]
        if not args.resume or not (CACHE / f"{task}-{g}.csv").exists()
    ]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for f in pool.map(task_cases, jobs):
            print("done", f, flush=True)
    summarize()
