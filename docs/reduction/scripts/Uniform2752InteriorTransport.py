"""Share exact transport arithmetic across the exit bands of one group.

Run directly for synthetic boundary checks and comparisons on actual rates.
This module does not alter the frozen schedule or the selected donor vectors.
"""
from functools import cache
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import Uniform2752InteriorFrozen as frozen

F = frozen.F
X = F.X
WIDTH = 48
LIMIT = 1 << 32
DIGIT = (1 << WIDTH) - 1
HIGH = 1 << (WIDTH - 1)


def frontier(paths):
    """Retain one representative of each undominated coefficient vector."""
    def dominates(a, b):
        return all(x >= y for x, y in zip(a, b, strict=True))

    kept = []
    for path in paths:
        flat = sum(path, ())
        if any(dominates(a, flat) for a, _ in kept):
            continue
        kept = [(a, p) for a, p in kept if not dominates(flat, a)]
        kept.append((flat, path))
    return tuple(p for _, p in kept)


@cache
def templates(guard):
    initial, layers = X.F.graph(guard)
    states = [[(a,), (b,)] for a, b in initial] if guard else [[()]]
    for _, columns, edges in layers[:4]:
        states = [[p + (columns[j],) for p in states[i]] for i, j in edges]
    short = frontier(p for choices in states for p in choices)
    long = [frontier((v,) for v in columns) for _, columns, _ in layers[4:]]
    assert len(short) == (130 if guard else 48)
    assert [len(group) for group in long] == [7, 6, 5, 4, 3, 2]
    # Rows belonging to a lag are consecutive. For the short lags, index j
    # has the same meaning across every lag. The long maxima are independent.
    groups = list(zip(*short, strict=True)) + [tuple(p[0] for p in group) for group in long]
    assert all(len(v) == 8 and min(v) >= 0 for group in groups for v in group)
    assert (sum(max(map(sum, group)) for group in groups) + 15) * LIMIT < HIGH
    return tuple(groups)


def pack(values):
    return sum(v << (i * WIDTH) for i, v in enumerate(values))


@cache
def guards(count):
    return HIGH * (((1 << (count * WIDTH)) - 1) // DIGIT)


def max_lanes(x, y, count):
    """Maximum independently in every lane, each input below HIGH."""
    g = guards(count)
    t = (g + x - y) & g
    mask = t - (t >> (WIDTH - 1))
    return y ^ ((x ^ y) & mask)


def reduce_paths(word, count, bands):
    """Halve the path count while retaining every band, padding with zeros."""
    while count > 1:
        count = (count + 1) // 2
        width = WIDTH * bands * count
        word = max_lanes(word & ((1 << width) - 1), word >> width, count * bands)
    return word


@cache
def columns(guard, bands):
    stride = WIDTH * bands
    table = templates(guard)
    rows = sum(table, ())
    return tuple(sum(v[i] << (j * stride) for j, v in enumerate(rows)) for i in range(8))


def compile_donor(guard, donors):
    """Return every short vector and six reduced long vectors for one date."""
    bands = len(donors)
    assert 1 <= bands <= 6
    assert all(len(v) == 10 and 0 <= min(v) <= max(v) < LIMIT for v in donors)
    amounts = tuple(map(pack, zip(*donors, strict=True)))
    dots = sum(a * t for a, t in zip(amounts[2:], columns(guard, bands), strict=True))
    result = {}
    for lag, group in enumerate(templates(guard), 9 if guard else 10):
        width = len(group) * bands * WIDTH
        word = dots & ((1 << width) - 1)
        dots >>= width
        result[lag] = word if lag <= 13 else reduce_paths(word, len(group), bands)
    assert not dots
    return amounts[0], amounts[1], result


def evaluate(guard, rows, bands):
    """Use None for dates excluded by the incoming flags."""
    early = paths = 0
    for lag, row in enumerate(rows, 9):
        if row is None or (lag == 9 and not guard):
            continue
        a, b, terms = row
        if lag == 9:
            early += 3 * a + 7 * b
        if lag == 10:
            early += a + 3 * b
        if lag == 11:
            early += b
        if lag <= 13:
            paths += terms[lag]
        else:
            early += terms[lag]
    answer = early + reduce_paths(paths, len(templates(guard)[0]), bands)
    return tuple((answer >> (i * WIDTH)) & DIGIT for i in range(bands))


def check(guard, lanes):
    bands = len(lanes)
    rows = [None if all(v == X.ZERO for v in row) else compile_donor(guard, row)
            for row in zip(*lanes, strict=True)]
    expected = tuple(X.transport(guard, lane) for lane in lanes)
    assert evaluate(guard, rows, bands) == expected


def boundary_checks():
    rng = Random(2752)
    for guard in (False, True):
        for bands in range(1, 7):
            for trial in range(12):
                def donor():
                    if trial == 0:
                        return (LIMIT - 1,) * 10
                    if trial == 1 or rng.randrange(4) == 0:
                        return X.ZERO
                    return tuple(rng.randrange(LIMIT) for _ in range(10))

                check(guard, tuple(tuple(donor() for _ in range(11)) for _ in range(bands)))
    print("144 boundary and random comparisons passed")


def rate_checks():
    # Site order depends on the date and incoming flags, not the band cap.
    # Record unmodified calls, then batch their inputs across caps.
    for u, q, j, triple in ((16, 22, 7, False), (32, 15, 11, True), (64, 4, 2, False)):
        lanes = []
        original = X.transport
        for cap in frozen.caps(q, 5):
            calls = []

            def collect(guard, rows):
                calls.append((guard, rows))
                return original(guard, rows)

            X.transport = collect
            try:
                F.P.rates(u, q, cap, j, triple, cover_price=F.price)
            finally:
                X.transport = original
            lanes.append(calls)
        seen = set()
        for calls in zip(*lanes, strict=True):
            assert len({guard for guard, _ in calls}) == 1
            if calls not in seen:
                seen.add(calls)
                check(calls[0][0], tuple(row for _, row in calls))
        print((u, q, j, triple), len(lanes), "bands,", len(seen), "distinct comparisons passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    boundary_checks()
    rate_checks()
