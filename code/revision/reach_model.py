"""Fit the recurrent world model and pilot on separate FetchReach samples."""

from pathlib import Path
import argparse, time
import numpy as np
import torch
from torch import nn
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "results/revision"
MODE = {"candidate": (7301, 32, 16384), "pilot": (7302, 64, 65536)}


class Forecast(nn.Module):
    def __init__(self, width):
        super().__init__()
        self.state = nn.Linear(3, width)
        self.gru = nn.GRUCell(6, width)
        self.next = nn.Linear(width, 4)
        self.success = nn.Linear(width, 1)
        self.width = width

    def start(self, x):
        return self.state(x / 0.15).tanh()

    def loss(self, x, r):
        h = self.start(x)
        cost = 0.0
        for t in range(4):
            features = torch.cat([F.one_hot(r[:, 2 * t], 4), F.one_hot(r[:, 2 * t + 1], 2)], 1).to(
                h.dtype
            )
            h = self.gru(features, h)
            if t < 3:
                cost = cost + F.cross_entropy(self.next(h), r[:, 2 * t + 2])
            else:
                cost = cost + F.binary_cross_entropy_with_logits(
                    self.success(h).flatten(), r[:, 8].float()
                )
        return cost


def load(path, label):
    m = Forecast(MODE[label][1])
    with np.load(path / (label + "_weights.npz")) as v:
        m.load_state_dict({k: torch.as_tensor(v[k]) for k in v.files})
    return m.double().eval()


def train(path, label):
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    seed, width, n = MODE[label]
    torch.manual_seed(seed)
    with np.load(path / (label + ".npz")) as f:
        x, r = torch.tensor(f["x"], dtype=torch.float32), torch.tensor(f["r"], dtype=torch.long)
    assert len(x) == n and r.shape == (n, 9)
    model = Forecast(width)
    optimizer = torch.optim.Adam(model.parameters(), lr=0.003)
    start = time.monotonic()
    for _ in range(30):
        for ib in torch.randperm(n).split(256):
            optimizer.zero_grad()
            loss = model.loss(x[ib], r[ib])
            loss.backward()
            optimizer.step()
        assert torch.isfinite(loss)
    np.savez(
        path / (label + "_weights.npz"),
        **{k: v.detach().numpy() for k, v in model.state_dict().items()},
    )
    print("Final weights", label, "seconds", round(time.monotonic() - start, 3), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("model", nargs="?", choices=list(MODE))
    a = cli.parse_args()
    for label in [a.model] if a.model else MODE:
        train(DATA, label)
