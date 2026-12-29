"""Decompose the trajectory error missed by the FetchReach pilot event."""

from pathlib import Path
import csv
import numpy as np

path = Path(__file__).resolve().parents[2] / "results/revision"
with np.load(path / "blind_tree.npz") as data:
    q, f = data["q_path"], data["event"]
    disagree = data["s"] != data["d"]
with np.load(path / "oracle_tree.npz") as data:
    price = data["true_price"]
# With deterministic reports and outcomes, TV is the mean model mass off the realized path.
v = (1.0 - q).mean()
delta = (f - price).mean()
miss = ((1.0 - q) * ~f).mean()
outside = (price - q * f).mean()
assert abs(v - delta - miss - outside) < 1.0e-12
row = dict(
    n=len(q),
    real_event=f.mean(),
    model_event=price.mean(),
    deterministic_tv=v,
    fixed_event_gap=delta,
    missed_mass=miss,
    outside_mass=outside,
    decision_disagreements=int(disagree.sum()),
    fraction=disagree.mean(),
)
with (path / "reach_decomposition.csv").open("w", newline="") as fp:
    w = csv.DictWriter(fp, fieldnames=list(row))
    w.writeheader()
    w.writerow(row)
print("Descriptive decomposition only", row)
