"""Upper bound for all regular histories at loads 46 through 73."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

from Uniform2754WorkerThreeEarlyWords import BASE, BOOKS, guardend, profiles, times
from Uniform2754WorkerThreeEarlyRates import S, initial_extra, prices, up

EXITS = (1, 2, 3, 5, 8, 13, 20, 29)
INITIAL, CENTER4, CENTER, ARRIVALS = 29, 15, 12, 14
SCALE = 1 << 176


def sizes(book):
    n = BOOKS[book][1]
    before = (INITIAL, CENTER4, CENTER, CENTER)[book]
    after = CENTER4 if book == 0 else CENTER
    return n, before, after


def spill(u, q):
    return (
        Q(comb(q, INITIAL + 1), u ** (INITIAL + 1))
        + Q(comb(q, CENTER4 + 1), (16 * u) ** (CENTER4 + 1))
        + 10 * Q(comb(q, CENTER + 1), BASE ** (CENTER + 1))
        + 11 * Q(comb(q, ARRIVALS + 1), 1024 ** (ARRIVALS + 1))
    )


@cache
def coefficients(book, support):
    # Each entry starts with an old run factor x+y*w or with an arrival
    # factor a+b*w summed over the permitted dates. No rate has entered yet.
    _, before, after = sizes(book)
    order = ARRIVALS if support else 0
    out = []
    for group in profiles(book):
        weights = Counter()
        for v, mult in group.items():
            a = sum(x for i, (x, y) in enumerate(v[1:]) if support >> i & 1)
            b = sum(y for i, (x, y) in enumerate(v[1:]) if support >> i & 1)
            weights[v[0], a, b] += mult
        masks = [
            [[0] * (after + 1) for c in range(before + 1)] for k in range(order + 1)
        ]
        for ((x, y), a, b), mult in weights.items():
            start = [mult] + [0] * after
            for rows in masks:
                v = start
                for c in range(before + 1):
                    rows[c] = [l + r for l, r in zip(rows[c], v, strict=True)]
                    v = times(v, x, y)
                start = times(start, a, b)
        out.append(masks)
    return out


@cache
def layers(book, support, p, limit):
    n, before, after = sizes(book)
    unit = 16 * n
    order = ARRIVALS if support else 0
    f = [
        p**k * (factorial(order) // factorial(k)) * (2 * BASE * unit) ** (order - k)
        for k in range(order + 1)
    ]
    den = n * factorial(order) * (2 * BASE * unit) ** order * S**4

    def entry(series, c, h):
        # A survivor needs one entering or arriving run. Every run that
        # does not survive contributes one exit.
        lo = max(0, h - c)
        hi = min(order, limit + h - c)
        return sum(f[k] * series[k][c][h] for k in range(lo, hi + 1))

    M = coefficients(book, support)
    out = [
        [tuple(entry(series, c, h) for series in M) for h in range(after + 1)]
        for c in range(before + 1)
    ]
    return out, [den * unit**c for c in range(before + 1)]


def valued(u, q, e, limit, direction, *, wave_window=False):
    p, _, g, rho = prices(u, q, e, wave_window=wave_window)
    assert direction in (-1, 1) and 0 < limit <= e
    V = [direction * up(direction * SCALE * x) for x in guardend(g)]
    for block in reversed(range(11)):
        book = 0 if block == 0 else 1 if block == 1 else 2 if block < 8 else 3
        i = 4 * block
        hits = p[i : i + 4]
        cost = rho[i : i + 4]
        support = sum(1 << l for l, x in enumerate(hits) if x)
        cap = limit if block < 9 else EXITS[-1]
        if block == 0:
            cap += initial_extra(u)
        # Enlarge positive arrival rates uniformly within this block.
        M, den = layers(book, support, max(hits), cap)
        coeff = [
            prod(cost[l] - S if mask >> l & 1 else S for l in range(4))
            for mask in range(16)
        ]
        Y = []
        for c, row in enumerate(M):
            tot = 0
            for w, v in zip(row, V, strict=True):
                value = sum(x * y for x, y in zip(w, coeff, strict=True))
                assert value >= 0
                tot += value * v
            Y.append(-direction * ((-direction * tot) // den[c]))
        V = Y
    return (
        sum(Q(comb(q, c) * (u - 1) ** (q - c), u**q) * x for c, x in enumerate(V))
        / SCALE
    )


def bound(u, q, trace, *, wave_window=False):
    assert 46 <= q <= 73 and u in (16, 32, 64)
    assert EXITS[-1] >= max(INITIAL, CENTER4 + ARRIVALS, CENTER + ARRIVALS)
    prob = spill(u, q)
    old = 0
    for e in EXITS:
        hi = valued(u, q, e, e, 1, wave_window=wave_window)
        lo = valued(u, q, e, old, -1, wave_window=wave_window) if old else 0
        assert hi >= lo
        prob += hi - lo
        if trace:
            _, r, g, _ = prices(u, q, e, wave_window=wave_window)
            print("peak", u, q, e, r, g, up((hi - lo) * 10**36), flush=True)
        old = e
    layers.cache_clear()
    return prob
