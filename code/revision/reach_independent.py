"""Independently check FetchReach forecasts, event prices and confidence bounds."""

from pathlib import Path
from itertools import product
from math import fsum, log, sqrt
from collections import defaultdict
import numpy as np
from scipy.special import softmax, expit
from scipy.stats import binomtest
from scipy.optimize import brentq
import csv

D = Path(__file__).resolve().parents[2] / "results/revision"


def data(file):
    with np.load(D / (file + ".npz")) as z:
        return {k: z[k] for k in z.files}


def rows(file):
    with (D / (file + ".csv")).open() as f:
        return list(csv.DictReader(f))


cand, pilot = [data(x + "_weights") for x in ("candidate", "pilot")]
trn = data("pilot")["r"].astype(int)
val = data("validation")
blind, full, ref = [data(x + "_tree") for x in ("blind", "oracle", "reference")]
r = val["r"].astype(int)
n, k = len(r), len(val["bits"])
assert (n, k) == (262144, 4096)
theta = data("controller")["theta"]
risk = [0.05 / 2, 0.05 / 16]
check = defaultdict(list)


def agree(name, x, y, tolerance=1.0e-9):
    gap = float(np.max(np.abs(np.asarray(x, dtype=float) - np.asarray(y, dtype=float))))
    assert gap <= tolerance, (name, gap)
    check[name].append(gap)


fit = np.empty((4, 4))
box = np.zeros((2, 4, 4, 2))
for t, l in product(range(4), range(4)):
    a = trn[trn[:, 2 * t] == l, 2 * t + 1]
    fit[t, l] = min(0.8, max(0.2, (sum(a) + 0.5) / (len(a) + 1)))
    b = r[r[:, 2 * t] == l, 2 * t + 1]
    for j, p in enumerate(risk):
        box[j, t, l] = (
            (0, 1)
            if not len(b)
            else binomtest(int(sum(b)), len(b)).proportion_ci(1 - p / 32, "exact")
        )


def leaves(report):
    return np.array(
        list(
            product(
                [report],
                range(2),
                range(4),
                range(2),
                range(4),
                range(2),
                range(4),
                range(2),
                range(2),
            )
        )
    )


def obs(m, x, path):
    def layer(tag, v):
        return v @ m[tag + ".weight"].astype(float).T + m[tag + ".bias"]

    h = np.tanh(layer("state", x / 0.15))
    q = np.ones(len(path))
    for t in range(4):
        z = np.c_[np.eye(4)[path[:, 2 * t]], np.eye(2)[path[:, 2 * t + 1]]]
        i = z @ m["gru.weight_ih"].astype(float).T + m["gru.bias_ih"]
        v = h @ m["gru.weight_hh"].astype(float).T + m["gru.bias_hh"]
        ri, zi, ni = np.split(i, 3, axis=-1)
        rh, zh, nh = np.split(v, 3, axis=-1)
        reset, carry = expit(ri + rh), expit(zi + zh)
        h = carry * h + (1 - carry) * np.tanh(ni + reset * nh)
        if t < 3:
            q *= softmax(layer("next", h), axis=1)[np.arange(len(path)), path[:, 2 * t + 2]]
    success = expit(layer("success", h)[:, 0])
    return q * np.where(path[:, -1], success, 1 - success), success


def direct(prob, path):
    total = np.ones(len(path))
    for t in range(4):
        u = prob[t, path[:, 2 * t]]
        total *= np.where(path[:, 2 * t + 1], u, 1 - u)
    return total


def backup(q, signal, intervals):
    def recurse(t, m, flag):
        u, v = np.split(m, 2)
        if t == 3:
            x, y = u.sum(), v.sum()
        else:
            x = sum(recurse(t + 1, c, b) for b, c in enumerate(np.split(u, 4)))
            y = sum(recurse(t + 1, c, b) for b, c in enumerate(np.split(v, 4)))
        lo, hi = intervals[t, flag]
        return max((1 - lo) * x + lo * y, (1 - hi) * x + hi * y)

    return recurse(0, q, signal)


unrestricted = np.tile([0.0, 1.0], (4, 4, 1))
actual = np.tile(theta, (4, 1))
for label, count, tables in [("validation", 32, blind), ("reference", 8, ref)]:
    source = val if label == "validation" else data("reference")
    for j in np.linspace(0, len(source["r"]) - 1, count, dtype=int):
        x, row = source["x"][j], source["r"][j]
        path = leaves(int(row[0]))
        q, final = obs(cand, x, path)
        pi = direct(actual, path)
        agree("integral", np.dot(pi, q), 1.0)
        where = np.all(path == row, axis=1)
        assert where.sum() == 1
        index = np.all(path[:, :7] == row[:7], axis=1) & (path[:, -1] == 1)
        agree("choice", int(final[index].argmax()), tables["d"][j], 0)
        agree("logged likelihood", q[where][0], tables["q_path"][j])
        truth = full if label == "validation" else ref
        agree("success forecast", np.dot(q * pi, path[:, -1]), truth["predicted"][j])
        if label == "reference":
            continue
        p, post = obs(pilot, x, path)
        agree("choice", int(post[index].argmax()), tables["s"][j], 0)
        event = p > q
        agree("event", event[where][0], tables["event"][j], 0)
        w = q * event
        agree("fitted price", w @ direct(fit, path), tables["gamma_price"][j])
        agree("actual price", w @ pi, truth["true_price"][j])
        agree("unrestricted price", backup(w, row[0], unrestricted), tables["worst"][j])
        for h in range(2):
            agree("interval price", backup(w, row[0], box[h]), tables["box" + str(h)][j])
print("Complete independent enumeration at 40 starts and 2048 leaves per start.", flush=True)


# Check the closed forms independently by root finding for each stake.
def mean_lower(x, alpha, width):
    ans = []
    for v in (0.006, 0.012, 0.025, 0.05, 0.1, 0.2, 0.4, 0.7, 0.95):
        z = v / width
        lhs = np.log1p(z * x).mean(dtype=np.float64) - log(9 / alpha) / len(x)

        def gap(m):
            return log(1 + z * m) - lhs

        ans.append(brentq(gap, -width, 10.0, xtol=1.0e-13))
    return max(ans) - 1.0e-7


def charge_upper(x, alpha, width):
    ans = [width]
    for v in (0.10, 0.25, 0.50, 0.75, 0.95, 0.9999):
        z = v / width
        lhs = np.log1p(-z * x).mean() - log(6 / alpha) / len(x)

        def gap(m):
            return log(1 - z * m) - lhs

        if gap(width) <= 0:
            ans.append(brentq(gap, 0.0, width, xtol=1.0e-13))
    return min(ans)


def group_lower(alpha):
    acc = var = 0.0
    for flag, alt in product(range(4), range(2)):
        mask = (r[:, 6] == flag) & (s == alt) & (d != s)
        one = r[mask & (r[:, 7] == alt), 8]
        two = r[mask & (r[:, 7] != alt), 8]
        if not len(one) or not len(two):
            continue
        w = (len(one) + len(two)) / n
        acc += w * (one.mean() - two.mean())
        var += w**2 * (1 / len(one) + 1 / len(two))
    return acc - sqrt(log(2 / alpha) / 2) * (sqrt(var) + 1 / sqrt(n)) - 1.0e-9


s, d = blind["s"], blind["d"]
ev = blind["event"].astype(float)
b, y = r[:, 7], r[:, 8]
v = fit[-1, r[:, 6]]
u = np.where(b, v, 1 - v)
F = np.full(n, 2.0)
dis = s != d
F[dis] = 1 + np.where(b[dis] == s[dis], y[dis], 1 - y[dis]) / u[dis]
G = direct(fit, r)
D0 = direct(actual, r)
agree("exact products", D0[:k], data("complete_products")["product"], 1.0e-14)
T = np.r_[0.0, np.geomspace(0.2**4, 1.0, k)]
assert np.array_equal(D0[:k] > T[:-1], val["bits"])
a = np.where(b, theta[r[:, 6]], 1 - theta[r[:, 6]])
gain = np.where(dis, np.where(b == s, y, -y), 0) / a
values = {}
for j, alpha in enumerate(risk):
    values["ordinary", alpha] = [mean_lower(ev - blind["worst"], alpha, 1.0), 0.0]
    values["full", alpha] = [
        mean_lower(ev - full["true_price"], alpha, 1.0),
        mean_lower(gain, alpha, 5.0),
    ]
    values["inputs", alpha] = [
        np.mean(ev - blind["box" + str(j)]) - sqrt(2 * log(2 / alpha) / n) - 1.0e-9,
        group_lower(alpha),
    ]
    for method in ("bits", "products"):
        bound = []
        for t, (pay, price, w, span) in enumerate(
            [(ev, blind["gamma_price"], 1.0, 1.0), (F, 2.0, 2.0, 6.0)]
        ):
            if method == "products":
                raw = pay - price
                z = pay[:k] * (1.0 - np.minimum(1.0, G[:k] / D0[:k]))
                cap = span + 1.0e-9
            else:
                indices = np.digitize(G, T, right=True)
                raw = pay * (G / T[indices]) - price
                z = np.zeros(k)
                for i in range(1, k):
                    if D0[i] > T[i] >= G[i]:
                        z[i] = k * pay[i] * G[i] * (T[i + 1] - T[i]) / (T[i] * T[i + 1])
                cap = span * (k * np.max(np.diff(T[1:]) / T[2:]) + 1.0e-9)
            lower = mean_lower(raw, alpha / 2, w)
            upper = charge_upper(z, alpha / 2, cap)
            bound.append(lower - upper)
            logrow = next(
                rec
                for rec in rows("reach_" + method[:-1] + "_detail")
                if float(rec["risk"]) == alpha and rec["target"] == ["TV", "loss"][t]
            )
            agree(
                "internals",
                [raw.mean(), lower, (z > 0).sum(), z.mean(), cap, upper],
                [
                    float(logrow[l])
                    for l in ("base", "ordinary", "count", "correction", "cap", "correction_upper")
                ],
            )
        values[method, alpha] = bound
for rec in rows("reach_blind") + rows("reach_controls"):
    key = rec["method"], float(rec["risk"])
    agree("endpoints", np.maximum(0, values.pop(key)), [float(rec["TV"]), float(rec["loss"])])
assert not values
refdata = data("reference")
a, b = refdata["r"][:, -2:].T
right = np.where(a, b, refdata["other"])
left = np.where(a, refdata["other"], b)
follow = np.where(ref["d"], right, left)
opt = np.maximum(left, right)
reference = {
    "observed": b,
    "following": follow,
    "best": opt,
    "predicted": ref["predicted"],
    "loss": opt - follow,
    "TV": 1.0 - ref["q_path"],
}
for rec in rows("reach_reference"):
    x = reference[rec["item"]].astype(float)
    mu = fsum(x) / len(x)
    se = sqrt(fsum((x - mu) ** 2) / (len(x) * (len(x) - 1)))
    half = sqrt(log(2.0 / float(rec["risk"])) / (2 * len(x)))
    agree(
        "reference mean, SE, limits",
        [mu, se, max(0, mu - half), min(1, mu + half)],
        [float(rec[l]) for l in ["estimate", "se", "low", "high"]],
    )
for name, distances in check.items():
    print(name, len(distances), max(distances))
print("ALL prospective comparisons independently rechecked.")
