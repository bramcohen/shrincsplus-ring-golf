"""Positive four-slot coefficients and nested exit limits for early first contacts."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache, lru_cache
from math import comb, factorial, prod

import Uniform2754WorkerThreeEarlyWords as CH
from Uniform2754WorkerThreeEarlyWords import guardend
from Uniform2754WorkerThreeEarlyPrices import COST, U
from Uniform2754WorkerThreeEarlySieve import B, SCALE, ceildiv

INITIAL, CENTER4, CENTER, ARRIVALS = 33, 18, 12, 14
EXITS = (1, 2, 3, 5, 8, 13, 20, 33)
BITS = 320
LAW = 1 << BITS
FIELD = BITS + 8
MASK = (1 << FIELD) - 1
ROUND = 1 << 200
assert EXITS[-1] >= max(INITIAL, CENTER4 + ARRIVALS, CENTER + ARRIVALS)


def spill(u, q):
    return (
        Q(comb(q, INITIAL + 1), u ** (INITIAL + 1))
        + Q(comb(q, CENTER4 + 1), (16 * u) ** (CENTER4 + 1))
        + 10 * Q(comb(q, CENTER + 1), B ** (CENTER + 1))
        + 11 * Q(comb(q, ARRIVALS + 1), 1024 ** (ARRIVALS + 1))
    )


def sizes(book):
    return (
        CH.BOOKS[book][1],
        (INITIAL, CENTER4, CENTER, CENTER)[book],
        CENTER4 if book == 0 else CENTER,
    )


def coefficients(book, support, forced):
    # Forbid a win on a set. Old runs, arrivals and a possible
    # compulsory arrival use the same target word in this sum.
    _, before, after = sizes(book)
    order = ARRIVALS - (forced >= 0) if support else 0
    assert forced < 0 or (support >> forced) & 1
    for group in CH.profiles(book):
        weights = Counter()
        for v, mult in group.items():
            a = sum(x for i, (x, y) in enumerate(v[1:]) if (support >> i) & 1)
            b = sum(y for i, (x, y) in enumerate(v[1:]) if (support >> i) & 1)
            weights[v[0], a, b, v[forced + 1] if forced >= 0 else (1, 0)] += mult
        masks = [
            [[0] * (after + 1) for c in range(before + 1)] for k in range(order + 1)
        ]
        for ((x, y), a, b, (s, t)), mult in weights.items():
            start = [s * mult, t * mult] + [0] * (after - 1)
            for rows in masks:
                v = start
                for c in range(before + 1):
                    rows[c] = [l + r for l, r in zip(rows[c], v, strict=True)]
                    v = CH.times(v, x, y)
                start = CH.times(start, a, b)
        yield masks


def pack(values):
    z = list(values)
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if not (i & bit):
                z[i] -= z[i | bit]
    assert min(z) >= 0 and sum(z) == values[0]
    return z


@cache
def law(book, support, forced):
    # Slots within a packed integer are nonnegative counts, one per
    # exact unresolved mask. The bound below prevents carries between
    # fields in every subsequent multiplication and prefix sum.
    n, before, after = sizes(book)
    have = int(forced >= 0)
    values = list(coefficients(book, support, forced))
    result = []
    for c in range(before + 1):
        layer = [[] for h in range(after + 1)]
        for m in range(len(values[0])):
            den = n * (16 * n) ** (c + m + have) * (2 * B) ** m * factorial(m)
            bound = support.bit_count() ** m
            for h in range(after + 1):
                raw = [arr[m][c][h] for arr in values]
                assert raw[0] <= bound * n * (16 * n) ** (c + m + have)
                z = pack(raw)
                if h > c + m + have:
                    assert not any(z)
                layer[h].append(
                    sum(ceildiv(v * LAW, den) << (FIELD * i) for i, v in enumerate(z))
                )
        result.append(layer)
    assert (
        sum(
            ceildiv(LAW * 4**k, (2 * B) ** k * factorial(k)) * B**k
            for k in range(ARRIVALS + 1)
        )
        < 1 << FIELD
    )
    return result


@lru_cache(maxsize=2048)
def layer(book, support, forced, p, cap):
    # Positive costs for exactly the permitted numbers of exits.
    assert 0 <= p < B
    result = []
    for c, byh in enumerate(law(book, support, forced)):
        fall = [1]
        for k in range(1, len(byh[0])):
            fall.append(fall[-1] * max(0, p - c - k + 1))
        row = []
        for h, packed in enumerate(byh):
            lo = max(0, h - c - (forced >= 0))
            stop = min(len(packed), cap + h - c - (forced >= 0) + 1)
            total = sum(fall[k] * packed[k] for k in range(lo, stop))
            if total:
                row.append((h, tuple((total >> (FIELD * i)) & MASK for i in range(16))))
        result.append(row)
    return result


FRONT = SCALE << 7
DEN = LAW * COST**4


def mix(j, v):
    # All no-change cases share one operator. Each other term
    # changes a single slot, either free or compulsory arrival.
    default = v[0] << 7
    free = Counter()
    arrivals = Counter()
    for z, amount in enumerate(v[1:]):
        if not amount:
            continue
        for f in range(1, z + 2):
            free[j + f] += amount << (7 - f)
        mass = amount << (5 - z)
        default += mass
        arrivals[j + z + 1] += mass
    assert default + sum(free.values()) + sum(arrivals.values()) == sum(v) << 7
    return default, free, arrivals


@cache
def states(j):
    out = []
    seen = {0}
    for b in range(11):
        split = sum(1 << l for l in range(4) if j < b * 4 + l <= 35)
        out.append((tuple(sorted(seen)), split))
        seen = {(2 * f + bit) % 8 for f in seen for bit in range(1 + bool(split))}
    return out, seen


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


@lru_cache(maxsize=1024)
def terminal(g, up):
    return tuple(
        (ceildiv if up else intdiv)(x.numerator * ROUND, x.denominator)
        for x in guardend(g)
    )


def intdiv(x, y):
    return x // y


@cache
def initial(u, q):
    return tuple(
        comb(q, c) * (u - 1) ** (q - c) if c <= q else 0 for c in range(INITIAL + 1)
    )


def mask_costs(j, i, H, free):
    normal = []
    changed = []
    for mask in range(16):
        slots = [H[i + l] if mask >> l & 1 else COST for l in range(4)]
        ok = not i <= j < i + 4 or (mask >> (j - i) & 1)
        normal.append(prod(slots) if ok else 0)
        changed.append(
            sum(
                free[i + l] * COST * prod(slots[:l] + slots[l + 1 :])
                for l in range(4)
                if free[i + l]
            )
            if ok
            else 0
        )
    return normal, changed


def weighted(matrix, cost, split):
    # Record the two possible outgoing flags at each c,h pair.
    quiet = [i for i in range(16) if not i & split and cost[i]]
    active = [i for i in range(16) if i & split and cost[i]]
    return [
        tuple(
            (
                h,
                sum(row[i] * cost[i] for i in quiet),
                sum(row[i] * cost[i] for i in active),
            )
            for h, row in byh
        )
        for byh in matrix
    ]


def through(matrix, V, f):
    left = V[2 * f % 8]
    right = V.get((2 * f + 1) % 8, left)
    return tuple(sum(a * left[h] + b * right[h] for h, a, b in row) for row in matrix)


def value(u, q, j, limit, up, prices, front):
    # V is the ordinary continuation. Z adds exactly one modified
    # slot. Fold the combination into V after the last such block
    # in reverse order.
    ordinary, free, arrivals = front
    ar, guard, H = prices
    rounds = ceildiv if up else intdiv
    blocks, ends = states(j)
    V = {f: terminal(guard[f >> 2], up) for f in ends}
    Z = {}
    first = (j + 1) // 4
    for b in reversed(range(11)):
        book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3
        i = b * 4
        cap = limit if b < 9 else EXITS[-1]
        if b == 0 and u == 16:
            cap += 2
        support = sum(1 << l for l in range(4) if ar[3][i + l])
        flags, split = blocks[b]
        pay, changed = mask_costs(j, i, H, free)
        forced = [l for l in range(4) if (support >> l & 1) and arrivals[i + l]]
        # Equal rate ceilings in different flags give identical matrices.
        operators = {}
        Y = {}
        W = {}
        for f in flags:
            p = ceildiv(max(ar[f >> 1][i : i + 4]), U)

            def operator(force=-1, modify=False):
                key = p, force, modify
                if key not in operators:
                    M = layer(book, support, force, p, cap)
                    operators[key] = weighted(M, changed if modify else pay, split)
                return operators[key]

            plain = operator()
            a = through(plain, V, f)
            Y[f] = tuple(rounds(x, DEN) for x in a)
            if Z or any(changed) or forced or b == first:
                assert b >= first
                z = [0] * len(a)
                if Z:
                    z = [x * FRONT for x in through(plain, Z, f)]
                if any(changed):
                    for c, x in enumerate(through(operator(modify=True), V, f)):
                        z[c] += x
                for l in forced:
                    for c, x in enumerate(through(operator(l), V, f)):
                        z[c] += x * arrivals[i + l]
                if b == first:
                    for c, x in enumerate(a):
                        z[c] += x * ordinary
                W[f] = tuple(rounds(x, DEN * FRONT) for x in z)
        V, Z = (W, {}) if b == first else (Y, W)
    assert not Z
    return dot(initial(u, q), V[0])


def bracket(u, q, j, e, previous, ar, guard, H, sieve):
    p = ar, guard, H
    f = mix(j, sieve)
    hi = value(u, q, j, e, True, p, f)
    lo = value(u, q, j, previous, False, p, f) if previous else 0
    assert hi >= lo
    return hi - lo
