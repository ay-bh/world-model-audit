"""Check replay estimates on simulated logs with and without feedback."""

from archives import *
from feedback import partial, replay_terms
from history_tree import tv

TAPE = A ** np.arange(J - 1, -1, -1)
ALL = np.arange(K**J)
BITS = ((ALL[:, None] // (K ** np.arange(J - 1, -1, -1))) % K).astype(np.int32)
CODES = (BITS // 2) @ TAPE
REPS = 128


def replay(task):
    start = time.monotonic()
    x, ep, wt = read(task, "test")
    tr, _, wtr = read(task, "train")
    u, v = partial(tr, wtr, J - 1)
    pick = u > v
    p, mu, tape, _, _, error = replay_terms(x, wt)
    q = hierarchy(*frequencies(tr), 4)
    pi = behavior(frequencies(x, wt * len(x))[0], 4)
    neutral = joint(q, np.full_like(pi, 1.0 / A)) * A**J
    z = joint(q, pi)
    commands = np.bincount(CODES, z, minlength=A**J)
    real = np.bincount((x // 2) @ TAPE, wt, minlength=A**J)
    tapeq = commands[CODES] * neutral
    actual = real[CODES] * neutral
    assert abs(tapeq.sum() - 1) < 1e-9 and abs(actual.sum() - 1) < 1e-9
    aa, bb = partial(x, wt, J - 1)
    base = (aa - bb)[pick].sum()
    out = []
    for j, (label, source, target) in enumerate(
        [("observed_tape", actual, actual), ("matched_tape", tapeq, tapeq), ("feedback", z, tapeq)]
    ):
        aa, bb = partial(BITS, source, J - 1)
        cc, _ = partial(BITS, target, J - 1)
        assert np.max(abs(cc - bb)) < 1e-10
        truth = tv(source, target)
        truth_event = (aa - bb)[pick].sum()
        assert abs(truth_event) <= truth + 1.0e-10
        for b, batch in enumerate(
            histograms(wt, source, REPS, [SEED, 615, j, list(TASKS).index(task)])
        ):
            for k, ww in enumerate(batch):
                sup = ww > 0
                y = BITS[sup]
                weights = ww[sup]
                _, _, t, _, _, err = replay_terms(y, weights)
                plug = err(t)
                a, c = partial(y, weights, J - 1)
                event = (a - c)[pick].sum()
                assert abs(event) <= plug + 1.0e-9
                out.append(
                    dict(
                        task=task,
                        law=label,
                        rep=b * 16 + k,
                        true_tv=truth,
                        true_event=truth_event,
                        plugin=plug,
                        event=event,
                        archive_tv=error(tape),
                        archive_event=base,
                    )
                )
    print(task, round(time.monotonic() - start, 1), flush=True)
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rows = pd.DataFrame([row for batch in pool.map(replay, TASKS) for row in batch])
    rows.to_csv(OUT / "replay-calibration.csv", index=False)
    t = rows.groupby(["law", "task"]).mean(numeric_only=True)
    print(t.groupby("law").median().drop(columns="rep").round(6).to_string())
    print("max synthetic null held", rows.query("law!='feedback'").event.max())
