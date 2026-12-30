"""Train an optional, small acoustic reader. Only the public Kokoro banks are inputs.

Run on the course materials that ship with this edition. The holdout is by
normalised text, not by MP3, and never enters a training batch. No recordings
or free text from users are consumed. No Python ML dependency at runtime.

Optional offline training, in a separate Python environment with NumPy,
SciPy, soundfile and CPU PyTorch: python checks/lia_train.py OUTPUT.json
Evaluate the quantized network with checks/lia_dictate.mjs on a rebuilt kit.
"""
import base64
from hashlib import sha256
import io
import json
from pathlib import Path
import random
import re

import numpy as np
from scipy.signal import resample_poly
import soundfile
import torch
from torch import nn
from torch.nn import functional as F

import pronunciation as audio

ABC = "_ аэиоупбтквсмнрл"
SEED = 101
N, STEP, BINS, WIDTH = 512, 240, 40, 64


def samples():
    for bank in ("words", "course"):
        src = audio.ROOT / "docs" / audio.BANKS[bank]
        for key, raw in audio.read_bank(bank, src.read_text(encoding="utf-8")).items():
            text = " ".join(re.sub("[,.!?]", "", key).split())
            valid = int(sha256(text.encode()).hexdigest()[:8], 16) % 16 == 0
            x, sr = soundfile.read(io.BytesIO(base64.b64decode(raw)), dtype="float32")
            yield valid, text, key, resample_poly(x, 16000, sr)


def filters():
    edges = np.geomspace(780, 8400, BINS + 2) - 700
    hz = np.arange(N // 2 + 1) * 16000 / N
    out = [np.maximum(0, np.minimum((hz-l)/(c-l), (r-hz)/(r-c)))
           for l, c, r in zip(edges, edges[1:], edges[2:])]
    return np.array(out, np.float32)


FILTERS = filters()


def feature(x):
    frames = np.lib.stride_tricks.sliding_window_view(x, N)[::STEP]
    spectrum = np.fft.rfft(frames * np.hanning(N), axis=1)
    power = (spectrum.real**2 + spectrum.imag**2).astype(np.float32)
    return torch.from_numpy((power @ FILTERS.T).copy())


class Conv(nn.Sequential):
    def __init__(self, ci, k, dil):
        super().__init__(nn.Conv1d(ci, WIDTH, k, padding=k//2*dil, dilation=dil, bias=False),
                         nn.BatchNorm1d(WIDTH), nn.ReLU(), nn.Dropout(.08))


def recognizer():
    net = nn.Sequential(Conv(BINS, 7, 1), Conv(WIDTH, 5, 1), Conv(WIDTH, 5, 2),
                        Conv(WIDTH, 5, 2), Conv(WIDTH, 5, 1), nn.Conv1d(WIDTH, len(ABC), 1))
    return net


def inputs(rows, augment):
    x, y = zip(*rows)
    lens = torch.tensor([len(row) for row in x])
    count = torch.tensor([len(row) for row in y])
    batch = nn.utils.rnn.pad_sequence(x, batch_first=True)
    b, t, f = batch.shape
    if augment:
        # Stretch time and shift the spectral envelope independently.
        def axis(size, jitter):
            return torch.arange(size)[None, :] * (1 + torch.rand(b, 1).sub(.5) * jitter)
        time = axis(t, .35)
        lens = torch.ceil(lens / time[:, 1]).long().clamp(max=t)
        bands = axis(f, .28) + torch.rand(b, 1).sub(.5) * 1.5
        grid = torch.stack([bands[:, None].expand(b,t,f)/(f-1), time[:, :, None].expand(b,t,f)/(t-1)], -1)
        batch = F.grid_sample(batch.unsqueeze(1), grid * 2 - 1, align_corners=True,
                              padding_mode='border').squeeze(1)
        noise = 10**(torch.rand(b, 1, 1)*4-6)
        batch += batch.amax((1,2),keepdim=True)*noise*torch.rand_like(batch)
    mask = (torch.arange(t)[None,:] < lens[:, None]).float()[:,:,None]
    logged = (batch / batch.amax((1,2),keepdim=True).clamp(min=1e-8) + 1e-5).log()
    centered = logged - (logged * mask).sum(1,keepdim=True) / lens[:, None, None]
    return (centered * mask / 3).transpose(1,2), torch.cat(y), lens, count


def groups(rows, training):
    order = list(rows)
    if training:
        random.shuffle(order)
    order.sort(key=lambda row: len(row[0]) // (32 if training else 16))
    groups = [order[i:i+48] for i in range(0,len(order),48)]
    if training:
        random.shuffle(groups)
    return groups


def accuracy(model, test):
    good = [0,0]
    totals = [0,0]
    mistakes = []
    with torch.no_grad():
        for rows in groups(test, False):
            x, _, lens, _ = inputs(rows, False)
            predicted = model(x).argmax(1)
            for (_, want), got, size in zip(rows, predicted, lens):
                text = ''.join(ABC[i] for i in want)
                answer = ''.join(ABC[i] for i in got[:size].unique_consecutive() if i).strip()
                idx = int(' ' in text)
                totals[idx] += 1
                good[idx] += int(answer == text)
                if text != answer:
                    mistakes.append((text,answer))
    print("holdout words / phrases", good, totals, mistakes[:2], flush=True)


def publish(model, path):
    layers = []
    for layer in model:
        if isinstance(layer, Conv):
            layer = torch.nn.utils.fusion.fuse_conv_bn_eval(layer[0],layer[1])
        w = layer.weight.detach().numpy().transpose(0,2,1).copy()
        scale = np.abs(w).max((1,2)) / 127
        values = np.rint(w/scale[:,None,None]).astype("i1")
        layers.append([layer.dilation[0], w.shape[1], layer.bias.detach().tolist(), scale.tolist(),
                       base64.b64encode(values.tobytes()).decode()])
    data = dict(abc=ABC, n=N, step=STEP, bins=BINS, layers=layers)
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",",":"))+"\n", encoding="utf-8", newline="\n")


def train(path, epochs=30):
    torch.manual_seed(SEED)
    torch.set_num_threads(5)
    random.seed(SEED)
    train, test = [], []
    for valid, text, _, x in samples():
        row = feature(x), torch.tensor([ABC.index(c) for c in text])
        (test if valid else train).append(row)
    model = recognizer()
    optimizer = torch.optim.AdamW(model.parameters(), lr=.003)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, epochs, eta_min=.0003)
    print("train", len(train), "holdout", len(test), flush=True)
    for epoch in range(epochs):
        model.train()
        losses = []
        for rows in groups(train, True):
            x, y, lens, count = inputs(rows, epoch > 1)
            logits = model(x).log_softmax(1).permute(2,0,1)
            loss = F.ctc_loss(logits, y, lens, count, zero_infinity=True)
            optimizer.zero_grad()
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 3.)
            optimizer.step()
            losses.append(loss.item())
        scheduler.step()
        model.eval()
        print(epoch+1, round(float(np.mean(losses)),4), flush=True)
        if (epoch+1)%5==0:
            accuracy(model,test)
    publish(model,path)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    train(parser.parse_args().output)
