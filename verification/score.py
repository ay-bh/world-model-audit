"""Check that both decision score formulas agree on examples and CartPole logs."""

from pathlib import Path
from itertools import product
from fractions import Fraction as F
import numpy as np, sys
from importlib.util import spec_from_file_location, module_from_spec

root = Path(sys.argv[1]).resolve()


count = 0
# With three actions, the logged choice can differ from both recommendations.
for a in (2, 3, 4, 5):
    for s, d, b, y in product(range(a), range(a), range(a), range(2)):
        for u in (F(1, 1001), F(1, 4), F(1, 2), F(19, 21)):
            hit = (b == s and y == 1) or (b == d and y == 0)
            prev = 1 + (u if s == d else F(int(hit))) / u
            new = 2 if s == d else 1 + 1 / u if hit else 1
            assert prev == new
            count += 1
print("Exact comparisons of the two forms of the score:", count)
path = root / "code/challenge/decision_audit.py"
spec = spec_from_file_location("audit_decision", path)
audit = module_from_spec(spec)
spec.loader.exec_module(audit)
source = root / "results/challenge/decisions/primary"
with np.load(source / "logs.npz") as f:
    xx = f["x"]
    log = f["records"]
with np.load(source / "models.npz") as f:
    q = f["q"]
a = audit.audit
g = a.fit(xx[: a.P], log[: a.P])
p = a.rows(xx[: a.P], log[: a.P], 0, True)
b = np.arange(2)[None, None, :, None]
y = np.arange(2)[None, None, None, :]
assert a.N == 262144
for i, cand in enumerate(["reduced", "history"]):
    s, d, prop, F_code = audit.options(p, q[i], g)
    s = s[:, :, None, None]
    d = d[:, :, None, None]
    hit = ((b == s) & (y == 1)) | ((b == d) & (y == 0))
    new = np.where(s == d, 2.0, np.where(hit, 1 + 1 / prop[:, :, :, None], 1.0))
    actual = new.reshape(a.NB, 32)
    np.testing.assert_array_equal(actual, F_code)
    idx = a.ids_for(xx[a.P :], log[a.P :], 0)
    np.testing.assert_array_equal(actual.ravel()[idx], F_code.ravel()[idx])
    print(cand, actual.size, "model paths and", len(idx), "logged decisions agree exactly")
