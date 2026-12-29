"""Check robot logs for duplicate episodes and repeated windows."""

from segments import TASKS, OMIT, file_groups, load
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import numpy as np
import csv
from scipy.spatial import cKDTree

L = 32


def digest(*parts):
    h = sha256()
    for p in parts:
        v = np.array(p, dtype="<f8", order="C", copy=True)
        v[v == 0] = 0.0
        h.update(v.tobytes())
    return h.hexdigest()


def windows(x, a, b):
    aa = np.ascontiguousarray(np.column_stack((x, a, b)), dtype="<f8")
    aa[aa == 0.0] = 0.0
    wt = np.random.default_rng(24053).bit_generator.random_raw(aa.shape[1]) | np.uint64(1)
    v = aa.view("<u8") @ wt
    p = np.power(np.uint64(0x9E3779B185EBCA87), np.arange(L, dtype=np.uint64))
    if len(v) < L:
        return np.zeros(0, dtype=np.uint64)
    return np.lib.stride_tricks.sliding_window_view(v, L) @ p


def index():
    for task in TASKS:
        orig = {i: k for k, v in file_groups(task, ordered=True, unfiltered=True) for i, _ in v}
        for sp, v in file_groups(task, unfiltered=True):
            for i, u in v:
                yield task, i, u, sp, orig[i]


def run():
    rows = sorted(index(), key=lambda r: (r[0], r[1]))
    complete, plain = defaultdict(list), defaultdict(list)
    bank, tag, subs, log = [], [], [], []
    for j, (task, i, u, s, d) in enumerate(rows):
        x, a, b, ts = load(i, u)
        key, total = digest(x, a, b), digest(x, a, b, ts)
        complete[total].append((task, i))
        plain[key].append((task, i))
        kept = i not in OMIT.get(task, {})
        log.append([task, i, s, d, len(x), key, total, int(kept)])
        if kept:
            bank.append(windows(x, a, b))
            tag.append(j)
            ix = np.rint(np.linspace(0, len(x) - 1, 32)).astype(int)
            subs.append(np.column_stack((x[ix], a[ix])).ravel())
        if (j + 1) % 500 == 0:
            print("checked", j + 1, flush=True)

    def groups(d):
        return sorted(ix for ix in d.values() if len(ix) > 1)

    print("identical signals", groups(plain), "with clock", groups(complete), flush=True)
    assert (
        groups(plain)
        == groups(complete)
        == [[("pour", 0), ("pour", 175)], [("pour", 1), ("pour", 176)]]
    )
    assert {(k, h, i) for k, v in OMIT.items() for h, i in v.items()} == {
        (g[0][0], g[1][1], g[0][1]) for g in groups(complete)
    }

    off = np.r_[0, np.cumsum(list(map(len, bank)))]
    h = np.hstack(bank)
    ids = np.repeat(np.arange(len(bank), dtype=np.int32), np.diff(off))
    rank = h.argsort(kind="stable")
    other = (h[rank[1:]] == h[rank[:-1]]) & (ids[rank[1:]] != ids[rank[:-1]])
    hits = np.flatnonzero(other)
    print("raw windows", len(h), "cross-episode fingerprint matches", len(hits), flush=True)

    # Fingerprints can collide. Compare the raw windows before counting duplicates.
    keys = np.unique(h[rank[hits]])
    at = np.flatnonzero(np.isin(h, keys))
    resolved = defaultdict(set)
    last = -1
    for loc in at:
        j = int(ids[loc])
        if j != last:
            task, i, u = rows[tag[j]][:3]
            v = load(i, u)
            arr = np.ascontiguousarray(np.column_stack(v[:3]), dtype="<f8")
            arr[arr == 0.0] = 0.0
            last = j
        st = int(loc - off[j])
        resolved[arr[st : st + L].tobytes()].add((task, i))
    matches = [sorted(w) for w in resolved.values() if len(w) > 1]
    print(
        "raw candidates",
        len(at),
        "exact shared windows",
        len(matches),
        "pairs",
        matches[:5],
        flush=True,
    )
    assert not matches

    ref = np.stack(subs)
    dist, near = cKDTree(ref).query(ref, k=2, workers=1)
    j = int(dist[:, 1].argmin())
    print(
        "smallest RMS difference at 32 equally spaced frames",
        dist[j, 1] / np.sqrt(ref.shape[1]),
        [rows[tag[m]][:2] for m in near[j]],
        flush=True,
    )
    target = Path(__file__).parent / "content.csv"
    header = [
        "task",
        "episode",
        "hash_split",
        "ordered_split",
        "frames",
        "telemetry",
        "telemetry_with_clock",
        "kept",
    ]
    if target.exists():
        with target.open() as f:
            r = csv.reader(f)
            assert next(r) == header
            assert list(r) == [list(map(str, x)) for x in log]
    else:
        with target.open("w", newline="") as f:
            w = csv.writer(f)
            w.writerow(header)
            w.writerows(log)
    print("files", len(rows), "retained", len(tag))


if __name__ == "__main__":
    run()
