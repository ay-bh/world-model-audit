# Auditing world models with limited controller access

Ayush Bhardwaj and Aditya V. Iyer

## Quick check

Run these commands from the repository root with Python 3.12. The setup
step downloads `data.zip` with the GitHub CLI and verifies the files.
For a manual download, place `data.zip` from [release v1.0.0](https://github.com/ay-bh/world-model-audit/releases/tag/v1.0.0)
in the repository root before running setup.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements-quick.txt
.venv/bin/python reproduce.py setup
.venv/bin/python reproduce.py quick
```

The quick run recomputes **9 of the 84 result tables**, runs separate checks
on the main saved results, and writes figures to `outputs/fig` and table
rows to `outputs/rows`.

## Refit the models or regenerate the data

Start from a fresh checkout for each run. Follow the setup steps above
through `reproduce.py setup`. Both modes require a C++17 compiler and
write to `results`. Replace `cached` with `full` to regenerate the data.

```sh
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python reproduce.py cached
```

- `cached` refits the models and recomputes **all 84 tables** in about an hour on a 12-core Apple M4 Pro.
- `full` also downloads the raw robot measurements and reruns the simulators. It requires `curl`.

## Where to find the experiments

Links marked with `*` open one analysis script from each group.

| Experiment | Study | Code |
| :--- | :--- | :--- |
| **CartPole** | Fixed-model study | [`code/challenge/pole_*`](code/challenge/pole_audit.py) |
| | Refits and decision loss | [`code/challenge/decision_*`](code/challenge/decision_audit.py) |
| | Known controller inputs | [`code/revision/ordinary*`](code/revision/ordinary_run.py) |
| **FetchReach** | Controller and data collection | [`code/revision/reach_collect.py`](code/revision/reach_collect.py) |
| | Recurrent models | [`code/revision/reach_model.py`](code/revision/reach_model.py) |
| | Controller access comparisons | [`code/revision/reach_audit.py`](code/revision/reach_audit.py) |
| | Audit using logged commands | [`diagnostics/reach`](diagnostics/reach/) |
| **FetchPush** | Simulation and repeated runs | [`code/restarts`](code/restarts/) |
| | Equal budgets for runs | [`code/challenge/confirm_*`](code/challenge/confirm_eval.py) |
| | Shifted success sensor | [`code/challenge/offset_*`](code/challenge/offset_eval.py) |
| | One comparison per run | [`code/challenge/single_*`](code/challenge/single_eval.py) |
| | Limited controller inspections | [`code/challenge/budget_*`](code/challenge/budget_eval.py) |
| **Robot logs** | Feedback and command replay | [`code/authority`](code/authority/) |
| | Model rankings under replay | [`code/challenge/archives.py`](code/challenge/archives.py) |
| | Replay bounds and checks | [`code/challenge/replay_*`](code/challenge/replay_bound.py) |
| | Dependence across episodes | [`code/challenge/sensitivity.py`](code/challenge/sensitivity.py) |
| | Power on synthetic episodes | [`code/challenge/known_truth.py`](code/challenge/known_truth.py) |

## Check the Lean proofs

Use Git and Elan to check the 27 numbered results.

```sh
git clone --depth 1 --branch v4.37.1 \
  https://github.com/leanprover-community/mathlib4.git proofs/vendor
(cd proofs/vendor && lake exe cache get)
python3 proofs/theorems/check.py --jobs 4
```

The proofs are in [`proofs/theorems/Full`](proofs/theorems/Full/).
[`Statements.lean`](proofs/theorems/Statements.lean) and
[`AppendixStatements.lean`](proofs/theorems/AppendixStatements.lean)
specify the statements for comparison. Their placeholders are separate
from the proofs.

For the additional finite checks, run these commands in order.

```sh
sh proofs/check.sh
sh verification/revision/run-lean.sh
```

## License and attribution

See [LICENSE](LICENSE) for the code and proofs and [ATTRIBUTION.txt](ATTRIBUTION.txt) for the data.
