"""Product guard probabilities from labelled columns and common missed targets."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as W


def columns():
    bits = int(
        re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", W.alphabet(), re.M)[1], 16
    )
    ranks = Counter()
    for _ in range(255):
        bits, w = divmod(bits, 1 << 16)
        word = (w & 15, (w >> 4) & 15, w >> 8)
        assert sum(word) == 22 and word[2] <= 22
        ranks[word] += 1
    assert bits == 0 and ranks.total() == 255
    sites = [
        x
        for x in range(2049)
        if any(z < 4 for y in W.children(x) for z in W.children(y))
    ]
    assert sites == [0, 512, 513, 1024, 1025, 1536, 1537]
    center = list(W.columns(0, ranks))
    side = [pair for i in sites[1:] for pair in W.columns(i, ranks)]
    return center, side


def missed(helpers, targets):
    """Four sets of failed tests, one bit per labelled target in each set.

    Also count the labels missing every test in a given subset at a fixed target.
    """
    hist = [Counter() for _ in targets]
    grouped = Counter()
    for h, size in helpers:
        failures = [0] * 4
        pos = 0
        for row, (t, count) in zip(hist, targets):
            missing = W.mask(h, t) ^ 15
            row[missing] += size
            span = ((1 << count) - 1) << pos
            for b in range(4):
                if missing >> b & 1:
                    failures[b] |= span
            pos += count
        assert pos == 1020
        grouped[tuple(failures)] += size
    totals = [
        [sum(n for v, n in row.items() if v & s == s) for s in range(16)]
        for row in hist
    ]
    return grouped, totals


def pairs(left, right):
    out = Counter()
    for (a, b, c, d), n in left.items():
        for (u, v, w, x), m in right.items():
            hits = 1020 - ((a & u) | (b & v) | (c & w) | (d & x)).bit_count()
            out[hits] += n * m
    return out


@cache
def laws():
    center, side = columns()
    inside, A = missed(center, center)
    outside, B = missed(side, center)
    assert inside.total() == 1020 and outside.total() == 6120
    neutral = Counter({((1 << 1020) - 1,) * 4: 1})
    hist = {
        (1, 0): pairs(inside, neutral),
        (2, 0): pairs(inside, inside),
        (1, 1): pairs(inside, outside),
    }
    means = {}
    other = W.union_counts()
    for k, t in product(range(4), repeat=2):
        numerator = 0
        for (_, n), row, col in zip(center, A, B):
            numerator += n * sum(
                (-1) ** s.bit_count() * row[s] ** k * col[s] ** t for s in range(16)
            )
        assert numerator == other[k][t]
        means[k, t] = Q(numerator, 1020 ** (k + 1) * 6120**t)
        if (k, t) in hist:
            h = hist[k, t]
            assert h.total() == 1020**k * 6120**t
            assert numerator == sum(x * y for x, y in h.items())
    return means, hist


def read_lean(src, pilot):
    """Read the explicit cases, preserving integer normalization and rejecting duplicates."""
    suffix = "6" if pilot else ""
    raw = src.split(f"def guardMean{suffix} :", 1)[1].split("| _, _ => (1, 1)", 1)
    assert len(raw) == 2
    means = {}
    for k, t, a, b in re.findall(r"\| (\d+), (\d+) => \((\d+), (\d+)\)", raw[0]):
        key = int(k), int(t)
        assert key not in means
        means[key] = Q(int(a), int(b))
    assert len(means) == raw[0].count("=>")
    raw = src.split(f"def guardHist{suffix} :", 1)[1].split("| _, _ => none", 1)
    assert len(raw) == 2
    hist = {}
    for k, t, size, data in re.findall(
        r"\| (\d+), (\d+) => some \((\d+), \[([^\]]*)\]\)", raw[0]
    ):
        key = int(k), int(t)
        assert key not in hist
        h = Counter()
        for x, m in re.findall(r"\((\d+),\s*(\d+)\)", data):
            assert int(x) not in h and int(m) > 0
            h[int(x)] = int(m)
        assert len(h) == data.count("(") and h.total() == int(size)
        hist[key] = h
    assert len(hist) == raw[0].count("=>")
    return means, hist
