"""Fit models of the next robot response given the history and current command."""

import argparse
import time
import numpy as np
import torch
from torch import nn
from torch.nn import functional as F
from segments import J, read
from fetch import TASKS, OUT
from history_tree import R, H, A, K, frequencies, hierarchy, empirical, histories, joint

CKPT = (2, 8, 32)
SEEDS = 3


def tables(train):
    a, b = frequencies(train)
    yield "marginal", np.full(R, (b.sum() + 0.5) / (a.sum() + 1.0))
    c = a.reshape(-1, 2).sum(0)
    v = b.reshape(-1, 2).sum(0)
    yield "command", ((v + 0.5) / (c + 1.0))[np.arange(R) % 2]
    for d in (0, 1, 2, 3, 4):
        yield "lag" + str(d), hierarchy(a, b, d)


class Process(nn.Module):
    def __init__(self):
        super().__init__()
        self.action = nn.Embedding(A, 8)
        self.previous = nn.Embedding(K + 1, 8)
        self.time = nn.Embedding(J, 8)
        self.rnn = nn.GRU(24, 32, batch_first=True)
        self.head = nn.Linear(32, 1)

    def forward(self, tape):
        # Reveal the current action and only past responses.
        z = torch.cat(
            [
                self.action(tape // 2),
                self.previous(F.pad(tape[:, :-1], (1, 0), value=K)),
                self.time(torch.arange(tape.shape[1]))[None].expand(len(tape), -1, -1),
            ],
            -1,
        )
        return self.head(self.rnn(z)[0]).squeeze(-1)

    @torch.inference_mode()
    def enumerate_rows(self):
        rows = []
        for j in range(J):
            n = K**j
            idx = torch.arange(n)
            past = (idx[:, None] // (K ** torch.arange(j - 1, -1, -1))) % K
            tape = torch.cat(
                [past.repeat_interleave(A, 0), 2 * (torch.arange(n * A) % A)[:, None]], 1
            )

            logits = torch.cat([self(x)[:, -1] for x in tape.split(2048)])
            rows.append(logits.double().sigmoid().numpy())
        return np.concatenate(rows)


def fit(train, task, seed):
    torch.manual_seed(904318 + seed + 50 * list(TASKS).index(task))
    net = Process()
    opt = torch.optim.AdamW(net.parameters(), lr=0.003, weight_decay=0.01)
    x = torch.tensor(train, dtype=torch.long)
    for step in range(1, max(CKPT) + 1):
        net.train()
        for ix in torch.randperm(len(train)).split(256):
            z = x[ix]
            loss = F.binary_cross_entropy_with_logits(net(z), (z % 2).float())
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(net.parameters(), 1.0)
            opt.step()
        if step in CKPT:
            net.eval()
            q = net.enumerate_rows()
            h, _, _ = histories(train[:300])
            with torch.no_grad():
                direct = net(x[:300]).double().sigmoid().numpy()
            assert np.max(abs(direct - q[h])) < 2e-6
            print(task, seed, step, float(loss.detach()), flush=True)
            yield f"gru{step}s{seed}", q


def learn(task, train, flag="models"):
    items = list(tables(train))
    for seed in range(SEEDS):
        items.extend(fit(train, task, seed))
        names, z = zip(*items)
        q = np.stack(z)
        assert q.shape == (len(names), R) and q.min() > 0 and q.max() < 1
        np.savez_compressed(OUT / f"{task}-{flag}.npz", name=names, q=q)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    cli = argparse.ArgumentParser()
    cli.add_argument("task", choices=list(TASKS))
    cli.add_argument("--refit", action="store_true")
    args = cli.parse_args()
    train = read(args.task, "train")[0]
    if args.refit:
        both = np.concatenate([train, read(args.task, "pilot")[0]])
        learn(args.task, both, "refit")
    else:
        learn(args.task, train)
