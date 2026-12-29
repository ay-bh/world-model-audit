"""Prepare ordinary logs and fitted models for the retrospective FetchReach audit."""

from pathlib import Path
import shutil
import numpy as np

here = Path(__file__).resolve().parent
root = here.parents[1]
inputs = here / "inputs"
modules = here / "modules"
inputs.mkdir(exist_ok=True)
modules.mkdir(exist_ok=True)
for name in ("ordinary.py", "reach_model.py", "reach_tree.py"):
    shutil.copyfile(root / "code/revision" / name, modules / name)
results = root / "results/revision"
for name in ("pilot_weights.npz", "candidate_weights.npz"):
    shutil.copyfile(results / name, inputs / name)
# Exclude comparison bits from the ordinary-log audit.
with np.load(results / "validation.npz") as log:
    np.savez(inputs / "records.npz", x=log["x"], r=log["r"])
print("Staged the start and path fields and the two sets of weights.")
