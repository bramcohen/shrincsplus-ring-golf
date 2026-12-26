"""Whole-word counting and interior occupancy for the detailed Product rows."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as W
from Uniform2754WorkerThreeProductLinear import SHAPES

BIN = 1 << 192
ROLES = (
    (1, 1, 1, 1),
    (2, 1, 1, 1),
    (4, 2, 1, 1),
    (0, 4, 2, 1),
    (0, 0, 4, 2),
    (0, 0, 0, 4),
)


def split(size, n):
    """Integer contributions after choosing adjacent dyadic amounts."""
    if n == 0:
        return 0
    j = (size // n).bit_length() - 1
    assert 0 <= j < 11 and (n << j) <= size < (n << (j + 1))
    first = 4096 * n - ((2048 * size) >> j)
    second = 2048 * n - first
    assert 0 <= min(first, second)
    return (first + BIN * second) * BIN**j


def grid(book):
    words = list(W.words(book).elements())
    end = tuple(max(col) + 1 for col in zip(*words))
    below = [
        [sum(1 << i for i, w in enumerate(words) if w[d] < t) for t in range(n + 1)]
        for d, n in enumerate(end)
    ]
    values = {}
    for x in product(*(range(n + 1) for n in end)):
        inside = (1 << len(words)) - 1
        for d, t in enumerate(x):
            inside &= below[d][t]
        values[x] = split(len(words), inside.bit_count())
    # Forward differences from the upper orthant, including boundary values.
    for d in range(4):
        for x in values:
            if x[d] < end[d]:
                y = x[:d] + (x[d] + 1,) + x[d + 1 :]
                values[x] -= values[y]
    for x, v in values.items():
        if not v:
            continue

        def count(a, b):
            covered = (1 << len(words)) - 1
            for d in range(a, b):
                covered &= below[d][x[d]]
            return covered.bit_count()

        windows = {(a, b): count(a, b) for a in range(5) for b in range(a, 5)}
        yield v, tuple(t == top for t, top in zip(x, end)), windows


def runs(start, unbounded, counts, mask):
    """Return one factor for a center and one per eligible activation date.

    Triples correspond to long exit, short exit and central survivor.
    """

    def streak(lo):
        row = [0] * 3
        for b in range(lo, 5):
            if any(mask >> d & 1 for d in range(lo, b + 1)):
                continue
            n = counts[lo, b]
            if b == 4:
                row[2] += n << lo
            elif unbounded[b]:
                row[int(b == 0)] += n << (3 + lo - b)
        return row

    center = tuple(streak(0))
    entrants = []
    for t in range(4):
        if t < start:
            entrants.append((0, 0, 0))
            continue
        row = [v // 2 for v in streak(t + 1)]
        if unbounded[t]:
            row[int(t == 0)] += 8 * counts[t, t]
        # Sends advance the bin once. Neither visits nor sends occupy a center.
        row[int(t < 2)] += 8 * counts[t, t + 1] * BIN
        entrants.append(tuple(row))
    return center, tuple(entrants)


def profiles(shape):
    book, start = SHAPES[shape]
    base = Counter()
    occupied = Counter()
    for v, unbounded, counts in grid(book):
        for mask in range(0, 16, 2):
            key = runs(start, unbounded, counts, mask)
            if mask == 0:
                base[key] += v
            occupied[key] += v * (-1) ** mask.bit_count()
    return base, occupied


def marked(rows, role):
    totals = Counter()
    for (center, by_date), v in rows.items():
        if v:
            cols = list(zip(*by_date))
            other = tuple(map(sum, cols))
            mark = (
                tuple(sum(a * b for a, b in zip(col, ROLES[role])) for col in cols)
                if role
                else ()
            )
            totals[center, other, mark] += v
    return {key: v for key, v in totals.items() if v}
