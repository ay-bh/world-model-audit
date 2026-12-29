"""Check finite examples of hidden error, comparison thresholds and decision loss."""

from fractions import Fraction as Q
from itertools import product, combinations
from math import prod, comb, log, sqrt
from pathlib import Path
import csv
from collections import Counter

F0, F1 = Q(0), Q(1)
coin = (0, 1)
half = Q(1, 2)
observed = (Q(2, 5), Q(4, 5))

systems = (observed, (observed[0], F0), (F1, observed[1]))
assert max(systems[0]) - systems[0][0] == Q(2, 5)
assert all(max(row) == row[0] for row in systems[1:])


def dist(given, law):
    return tuple(p * q for p, v in zip(given, law) for q in (1 - v, v))


real = dist((half, half), systems[0])
assert real == (Q(3, 10), Q(1, 5), Q(1, 10), Q(2, 5))


def row(start, assignment):
    return assignment[start // 2] ^ (start % 2)


for M in range(1, 7):
    for seed in product(coin, repeat=M):
        assignments = [row(s, seed) for s in range(2 * M)]
        assert assignments.count(0) == assignments.count(1) == M
        p = [dist((1 - j, j), systems[j + 1]) for j in assignments]
        assert tuple(sum(x) / (2 * M) for x in zip(*p)) == real

nt = matches = collisions = 0
for M in range(1, 5):
    for n in range(1, 5):
        B = 0
        for starts in product(range(2 * M), repeat=n):
            nt += 1
            r = len({s // 2 for s in starts})
            law = Counter(tuple(row(s, seed) for s in starts) for seed in product(coin, repeat=M))

            assert len(law) == 2**r and set(law.values()) == {2 ** (M - r)}
            tv = 1 - Q(len(law), 2**n)
            assert 0 <= tv <= int(r < n)
            if r == n:
                assert tv == 0
                matches += 1
            else:
                B += 1
                assert tv > 0
                collisions += 1

        assert Q(B, (2 * M) ** n) == 1 - Q(prod(range(M - n + 1, M + 1)), M**n)
        assert Q(B, (2 * M) ** n) <= Q(comb(n, 2), M)
print(
    "Start vectors checked",
    nt,
    "distinct-pair vectors",
    matches,
    "vectors with repeated pairs",
    collisions,
)

trials = 0
for j in coin:
    old = dist((1 - j, j), systems[j + 1])
    for eps in (Q(1, 10000), Q(1, 10), Q(2, 5), Q(1)):
        mix = tuple((1 - eps) * w + eps * half for w in (1 - j, j))
        assert min(mix) > 0 and min(mix) == eps * half
        z = dist(mix, systems[j + 1])
        assert sum(abs(a - b) for a, b in zip(old, z)) * half == eps * half
        assert systems[j + 1][0] >= systems[j + 1][1]
        for n in (1, 2, 3):
            tv = (
                sum(
                    abs(prod(old[k] for k in seq) - prod(z[k] for k in seq))
                    for seq in product(range(4), repeat=n)
                )
                * half
            )
            assert tv == 1 - (1 - eps / 2) ** n <= n * eps
            trials += 1
print(
    "Strict positivity. Exact product-TV checks",
    trials,
    "with the model recommendation optimal in every replacement.",
)


xs = [Q(i, 8) for i in range(9)]
values = sorted(set(xs + [Q(1, 100), Q(1, 3), Q(3, 10), Q(99, 100)]))
grids = tests = uniform = 0
for k in range(1, 9):
    for inside in combinations(xs[1:-1], k - 1):
        grid = (F0, *inside, F1)
        grids += 1
        isuniform = all(k * (t - s) == 1 for s, t in zip(grid, grid[1:]))
        if isuniform:
            uniform += 1
        T = {g: next(z for z in grid if z >= g) for g in values}
        for D, G in product(values, repeat=2):
            z = F0

            for u, v in zip(grid, grid[1:]):
                flag = int(D > u)
                charge = F0
                if flag and 0 < G <= u:
                    charge = k * G * (1 / u - 1 / v)
                assert (u or charge == 0) and F0 <= charge <= k
                direct = k * int(G > 0 and G <= u) * flag * (G / u - G / v) if u else 0
                assert charge == direct
                if G > 0 and isuniform:
                    assert charge <= 1 / G
                z += charge
            M = max(T[D], T[G])
            w = G / M if M else F0
            assert (G / T[G] if G else F0) - z / k == w
            assert 0 <= w <= 1 and D * w <= G
            for F in (Q(1), Q(2), Q(5, 2), Q(101)):
                assert all((G - D) * r <= (G - D * w) * F for r in (F0, F1))
            tests += 1
assert grids == 128 and uniform == 4
for n in range(2, 500):
    m = n - n // 2
    assert all(1 <= min(k, m) <= k <= 2 * min(k, m) for k in range(1, n + 1))
print(
    "Grids",
    grids,
    "path-product pairs over grids",
    tests,
    "including exact ties and zero products.",
)


cases = 0
for k in (1, 2, 4, 8, 16, 32, 64, 128):
    for p, q in product([Q(0), Q(1, 20), Q(1, 3), Q(1, 2), Q(1)], repeat=2):
        ps = [p, q] * (k // 2) if k > 1 else [p]
        mu = sum(ps) / k
        assert prod(1 - x / 2 for x in ps) <= (1 - mu / 2) ** k
        mass = [1.0]
        for x in ps:
            t = float(x)
            mass = [(1 - t) * a + t * b for a, b in zip(mass + [0.0], [0.0] + mass)]
        for rho in (0.005, 0.025, 0.125):
            fail = 0.0
            for n, w in enumerate(mass):
                upper = 2 * n / k + 2 * log(1 / rho) / k
                exact = 2 * (1 - (rho * 2 ** (-n)) ** (1 / k))
                assert upper + 1e-12 >= exact
                if upper < float(mu):
                    fail += w
            assert fail <= rho + 1e-12
            cases += 1
print(
    "Upper endpoint for bounded independent corrections.",
    cases,
    "Bernoulli examples with heterogeneous means.",
)
p = Path("results/challenge/floor-grid.csv")
with p.open() as f:
    r = [{k: float(v) for k, v in row.items()} for row in csv.DictReader(f)]
assert len(r) == 280
for j, v in enumerate(r, 1):
    assert v["n"] == 2**20 and v["eta"] == j / 1000
    logterm = log(2 / (0.05 / 560))
    half = sqrt(2 * logterm) * v["se"] + 7 * logterm / (3 * (v["n"] - 1)) + 1.0e-7
    assert abs(v["mean"] - half - v["lower"]) < 1e-12 and abs(v["mean"] + half - v["upper"]) < 1e-12
points = [100 * r[0][k] for k in ("mean", "lower", "upper")]
assert [round(x, 2) for x in points] == [4.51, 4.49, 4.52]
assert max(v["eta"] for v in r if v["upper"] <= 0.05) == 0.153
assert min(v["eta"] for v in r if v["lower"] > 0.05) == 0.162
print("At 0.1 percent, mean, lower, upper in percentage points", *points)
print("Finite checks passed.")
