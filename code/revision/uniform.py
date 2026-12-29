"""Check the smooth construction with uniformly distributed starts."""

from fractions import Fraction as Q
from math import factorial, log, comb, sqrt, expm1
from itertools import product


def row(z, kind):
    t = z * z
    a, b = {}, {}
    for o, d, y in product([0, 1], repeat=3):
        u = z if o else -z
        report = (3 + u) / 6 if kind else Q(1, 2)
        deviate = (8 - 3 * u + t) / 16 if kind else Q(1, 2)
        real = (
            Q(3, 4) - 3 * u / 20
            if kind
            else Q(3, 4) + (t * (1 - t) / 160 if d else -t * (17 - t) / 160)
        )
        model = Q(11, 20) - t / 10 if d else Q(19, 20)
        pi = deviate if d else 1 - deviate
        a[o, d, y] = report * pi * (real if y else 1 - real)
        b[o, d, y] = Q(1, 2) * pi * (model if y else 1 - model)
        assert Q(1, 4) <= pi <= Q(3, 4)
        assert (a[o, d, y] > b[o, d, y]) == (d == y)
    assert sum(a.values()) == sum(b.values()) == 1
    tv = sum(abs(a[k] - b[k]) for k in a) / 2
    assert tv == Q(1, 5) + (3 * t / 40 if kind else t * (17 - t) / 160)
    if not kind:
        assert sum(w for (o, d, y), w in a.items() if y) == sum(
            w for (o, d, y), w in b.items() if y
        )
        succ = [sum(w for (o, d, y), w in a.items() if d == q and y) * 2 for q in [0, 1]]
        assert succ[1] - succ[0] == t * (9 - t) / 80
    return a


for j in range(1025):
    z = Q(j, 1024)
    true, left, right = row(z, False), row(z, True), row(-z, True)
    assert all(true[k] == (left[k] + right[k]) / 2 for k in true)
print("All eight real masses coincide after mixing at each of 1025 rational amplitudes.")

B = 512
eps = Q(1, 32)
m = 1 - Q(96, B) * (2 * eps + Q(2, 3))
assert m == 1 - Q(70, 512)
assert max(Q(5, 16), Q(1, 6), Q(3, 20), Q(34, 160), Q(1, 5)) * B == 160
n = 2**18
k = 2**12
alpha = Q(1, 20)
collision = Q(comb(n, 2), 2**48)
assert alpha + collision < Q(50123, 10**6)

a = Q(439, 100)
b = Q(3018, 1000)
c = Q(691, 100)
for y, r in [(a, 80), (b, Q(1000, 49)), (c, 1000)]:
    assert sum(y**i / factorial(i) for i in range(30)) > r

m1, m2, m3 = Q(29, 10000), Q(24, 10000), Q(364, 100000)
assert m1**2 > a / (2 * n) and m2**2 > b / (2 * n) and m3**2 > c / (2 * n)

pen_tv = Q(43, 10000)
pen_d = Q(129, 10000)
assert 4 * a / k < pen_tv and 12 * a / k < pen_d
v = Q(1, 5) + m / 10 - Q(21, 20) * (m1 + m3) - pen_tv
d = m / 10 - 2 * (m1 + m2) - pen_d
assert v > Q(11, 40) and d > Q(628, 10000)
print("Ordinary cap", float(alpha + collision), "mass lower bound", m, "Lipschitz cap", 160)
print("Certified using rational margins, TV and loss", v, d, float(v), float(d))
print(
    "Using direct floating-point margins",
    0.2
    + float(m) / 10
    - 1.05 * (sqrt(log(80) / (2 * n)) + sqrt(log(1000) / (2 * n)))
    + 4 * expm1(-log(80) / k),
    float(m) / 10
    - 2 * (sqrt(log(80) / (2 * n)) + sqrt(log(1000 / 49) / (2 * n)))
    + 12 * expm1(-log(80) / k),
)
