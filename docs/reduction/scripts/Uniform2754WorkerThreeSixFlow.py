"""Six counter transitions and the eight scaled width prices."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product

from Uniform2754WorkerThreeSixInputs import (
    WIDTHS,
    bank,
    entry,
    scale,
    deck,
    weight,
    first_totals,
)
from Uniform2754WorkerThreeSixRank import rate, kind
from Uniform2754WorkerThreeSixPrefix import D, marks, streams
from math import comb


@cache
def factors(u, b, k, i, j, m):
    """The inner dot product and the two powers from Six.lineCost."""
    den, _ = scale(u, b)
    radix = 255 if b < 2 else 1445
    x = bank(u)[m]
    f = [[entry(x, h, s) for s in range(7)] for h in range(2)]
    rows = []
    for n in range(7 - k):
        mul = den ** (6 - n) * (16 * radix) ** (6 - k - n)
        for e in range(n + 1):
            t = sum(
                x * y
                for h in range(2)
                for x, y in zip(rate(kind(u, b), k, e, n - e, i, j, h), f[h])
            )
            rows.append((n, e + 7 * (n - e), mul * t))
    return rows


def price(u, b, k, x, i, j, M, m, bits):
    return sum(
        ((M >> (bits * r)) % (1 << bits)) * w
        for n, r, w in factors(u, b, k, i, j, m)
        if n + x + k <= 6 and w
    )


def palette(t, n, v):
    a = min(t, n)
    h = int(t == 2)
    return v(1) ** (n - a) * v(2) ** (a - h) * v(4) ** h


@cache
def incoming(u, b, n, y, z, ty, tz, q=6, bits=112):
    """integerBlock with n=q-k-x and E and L at offsets 1 and q+1."""
    den, num = scale(u, b)
    E = 1 << bits
    H = E ** (q + 1)
    t = den // 2048
    Y = palette(ty, y, lambda a: 1 + t * a * (H + (E if a == 4 else 0)))
    Z = palette(tz, z, lambda a: 1 + t * (a * E + H))
    spare = 1 + (t if z == 4 else num) * E + (t if y == 4 or z == 4 else num) * H
    assert 0 <= num <= t and (1 + 8 * t) ** q < E
    return Y * Z * spare ** (n - y - z)


def count(u, b, k, x, y, z, ty, tz, h):
    return price(u, b, k, x, h, 1, incoming(u, b, 6 - k - x, y, z, ty, tz), 6 - b, 112)


def windows():
    for k in range(7):
        for x in range(7 - k):
            for y in range(7 - k - x):
                for z in range(7 - k - x - y):
                    for ty, tz in product(range(4 if y else 1), range(4 if z else 1)):
                        for h in range(2):
                            yield k, x, y, z, ty, tz, h


def up34(z):
    shift = max(0, z.bit_length() - 34)
    return ((z + (1 << shift) - 1) >> shift) << shift


def check_steps():
    cases = positive = 0
    for u in WIDTHS:
        for b in range(6, 0, -1):
            best = Counter()
            fees = bank(u)[7 - b]
            for k, x, y, z, ty, tz, h in windows():
                v = count(u, b, k, x, y, z, ty, tz, h)
                cases += 1
                best[h, k] = max(best[h, k], v)
                assert v <= entry(fees, h, k), (u, b, k, x, y, z, ty, tz, h)
            # Check every column against the maximum, including zero columns.
            for h, k in product(range(2), range(7)):
                assert up34(best[h, k]) == entry(fees, h, k)
                positive += best[h, k] > 0
    assert (cases, positive) == (57456, 201)
    print("Counter inequalities", cases, "positive maxima", positive)


def young(u, b, w, q):
    """Merge the oldest count and its tag in the prescribed mass."""
    den, num = scale(u, b)
    unit = 2 * (den // 4096)
    assert max(1 + 3 * unit, 1 + 2 * num) <= 2**14
    for k, i, g, f, m in {(k, i, g, f, m) for k, i, g, _, f, m, _ in marks(q)}:
        r = q - k - i - g
        bits = 198 + 14 * (r + g)
        E = 1 << bits
        H = E ** (q + 1)
        z = w[k, i, g, 0, f, m, 0]
        for c in range(1, r + 1):
            x = w[k, i, g, c, f, m, 0]
            y = w[k, i, g, c, f, m, 1]
            z = z * (1 + num * (E + H)) + (1 + unit * (E + H)) ** (c - 1) * (
                x * (1 + unit * (E + H)) + y * (1 + unit * (2 * E + H))
            )
        z *= (1 + unit * H) ** (g - m) * (1 + 2 * unit * H) ** m
        if z:
            yield k, i, g, f, m, z, bits


def stage(u, b, w):
    total = sum(
        price(u, b, k, i, 0, 0, z, 6 - b, bits)
        for k, i, _, _, _, z, bits in young(u, b, w, 6)
    )
    return weight(u, 6) * Q(total, D * deck(u, b))


def rootprice(u):
    total = sum(
        comb(6, k) * (u - 1) ** (6 - k) * price(u, 0, k, 0, 0, 0, 1, 6, 112)
        for k in range(7)
    )
    return weight(u, 6) * Q(total, u**6 * deck(u, 0))


def prices(u):
    w = list(streams(u))
    seed = bank(u)[0]
    z = sum(v * entry(seed, 1, a[0]) for a, v in w[6].items())
    assert z == sum(v * entry(seed, 1, k) for k, v in enumerate(first_totals(u)))
    initial = weight(u, 6) * Q(z, D * deck(u, 7))
    root = rootprice(u)
    assert root == 0
    return [initial] + [stage(u, b, w[b - 1]) for b in range(6, 0, -1)] + [root]
