"""Summarize the gap between trajectory error and the recorded-start limit C."""

import numpy as np
import pandas as pd
from fetch_physics import OUT
from push_jobs import main_jobs, extra_jobs


def summarize():
    rows = []
    for model, shift, pol in main_jobs() + extra_jobs():
        data = np.load(OUT / f"oracle-{model}_{shift}_{pol}.npz")
        r, c, v = [data[k] for k in ("r", "c", "v")]
        diff = v - c
        assert len(v) == 4096 and np.min(diff) > -1e-6
        rows.append(
            dict(
                model=model,
                shift=shift,
                policy=pol,
                r=r.mean(),
                c=c.mean(),
                v=v.mean(),
                gap=diff.mean(),
                se_gap=diff.std(ddof=1) / np.sqrt(len(diff)),
            )
        )
    return pd.DataFrame(rows)


if __name__ == "__main__":
    table = summarize()
    table.to_csv(OUT / "grid.csv", index=False)
    print(len(table), "settings including the exact model and 8 stress conditions")
