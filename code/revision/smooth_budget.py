"""Check inspection bounds for smooth dynamics, including an adaptive example."""

from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, factorial


def exact_row(a, sign):
    t = a * a
    d = {}
    for o in (0, 1):
        u = sign * (2 * o - 1) * a
        p = (3 + u) / 6
        e = (8 - 3 * u + t) / 16 if sign else Q(1, 2)
        for j, y in product([0, 1], repeat=2):
            if sign:
                v = Q(3, 4) - Q(3, 20) * u
            else:
                v = Q(3, 4) + (t * (1 - t) / 160 if j else -t * (17 - t) / 160)
            d[o, j, y] = p * (e if j else 1 - e) * (v if y else 1 - v)
    assert sum(d.values()) == 1
    return d


def tiny():
    r = [{s: exact_row(a, s) for s in (-1, 0, 1)} for a in [Q(1, 3), Q(3, 4)]]
    logs = list(product(r[0][0], r[1][0]))

    # The first reply determines whether the audit switches records.
    def ask(log, replies):
        i = int(log[0][2] == log[1][1])
        first = replies[i]
        j = i if first else 1 - i
        return (first, replies[j])

    memo = {}

    def probabilities(affected, log):
        key = affected, log
        if key in memo:
            return memo[key]
        total = identical = Q(0)
        for signs in product(*[(-1, 1) if v else (0,) for v in affected]):
            p = r[0][signs[0]][log[0]] * r[1][signs[1]][log[1]] / 2 ** sum(affected)
            total += p
            if ask(log, signs) == (0, 0):
                identical += p
        memo[key] = total, identical
        return memo[key]

    minimum = Q(1)
    counter = 0
    for pair in permutations(range(16), 2):
        groups = [tuple(int(cell // 4 == j) for cell in pair) for j in range(4)]
        for log in logs:
            p = r[0][0][log[0]] * r[1][0][log[1]]
            same = Q(0)
            for group in groups:
                total, ok = probabilities(group, log)
                assert total == p
                same += ok / 4
            assert same >= p / 2
            minimum = min(minimum, same / p)
            counter += 1
    assert counter == 15360 and minimum == Q(1, 2)
    print(
        counter,
        "distinct-cell record configurations. Minimum retained transcript probability ratio",
        minimum,
    )


def constants():
    for x, q in [(Q(439, 100), 80), (Q(37, 10), 40)]:
        assert sum(x**i / factorial(i) for i in range(30)) > q
    assert Q(439, 200) < Q(149, 100) ** 2 and Q(37, 20) < Q(137, 100) ** 2
    assert 2 * (Q(149, 100) + Q(137, 100)) < 6
    assert 12 * Q(439, 100) * Q(3, 2) < 80
    assert Q(1, 20) + Q(1, 8) + Q(1, 2) < Q(19, 20)
    assert Q(1, 4) * (1 / (1 - Q(6, 400)) - 1) < Q(1, 10) ** 2
    assert Q(34, 160) + Q(2, 20) == Q(5, 16)
    for d in [2, 6, 10, 16, 36, 38, 48, 64, 128]:
        M = 2**d
        n = 2 ** ((d - 2) // 2)
        assert M >= 4 * n * n and Q(comb(n, 2), M) <= Q(1, 8)
        for k in [1, n, max(1, n // 3), max(1, n - 3)]:
            s = 1 << ((2 * k - 1).bit_length())
            assert 2 * k <= s < 4 * k and M % s == 0
        b = Q(32 * d, 3)
        assert 2 * d / b * (Q(1, 16) + Q(2, 3)) == Q(70, 512)
        assert Q(5, 16) * b == Q(10 * d, 3)
    print("All rational bounds for the two precision terms verified.")
    print("At d=48 the certified sample range ends at", 2**23, "runs.")


if __name__ == "__main__":
    tiny()
    constants()
