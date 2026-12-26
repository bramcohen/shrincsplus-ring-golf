"""Integer terminal coefficients for Ordered.Census at dates 32 through 43."""

import re
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial

import Uniform2754WorkerThreeGuard as G

RADIX = 2025
WORD = 16 * RADIX
UNIT = 1 << 72
# The last step of early29 may request one extra center.
END = 29
SOURCES = {
    36: "bd08d02ff491f50d181fb79c1fdd6b6a795e6e28f8ccb18b598d063c7ea5cf15",
    40: "238b388852bd305bee819db6e0bb3ab7e0fa935ff2137a16538752e23140b4fc",
}


def degrees(j):
    assert 32 <= j <= 43
    top = min(10, 43 - j) if j < 36 else 10 if j < 40 else (1 << (44 - j)) + 1
    return range(3, top + 1)


@cache
def factors(stop):
    raw = (
        G.fold.SRC / f"Uniform2754ChainOrderedProofNativeFactors{stop}.lean"
    ).read_bytes()
    assert sha256(raw).hexdigest() == SOURCES[stop]
    parse = (lambda x: int(x, 16)) if stop == 36 else Q
    ans = {}
    for j in range(stop - 4, stop):
        part = raw.decode().split(f"def pair{j+1} : ")[1].split("\n\n")[0]
        rows = {
            int(d): (parse(x), parse(y))
            for d, x, y in re.findall(
                r"^  \| (\d+) => \(([^,]+),([^)]+)\)$", part, re.M
            )
        }
        assert set(rows) == set(degrees(j))
        ans[j] = rows
    return ans


@cache
def takes():
    # Coefficients of FastEnd.evaluate, prior to finite differencing.
    out = {
        (k, h): [[0] * (k + h + 1) for _ in range(5)]
        for k in range(END + 1)
        for h in range(END + 1 - k)
    }
    bank = G.bank()
    assert sum(bank.values()) == 16 * RADIX

    def times(v, a, b):
        return [x * a + y * b for x, y in zip(v + [0], [0] + v, strict=True)]

    for (d, a, b, c, e), weight in bank.items():
        front = [weight]
        for k in range(END + 1):
            v = front
            for h in range(END + 1 - k):
                row = out[k, h][d]
                for i, x in enumerate(v):
                    row[i] += x
                if k + h < END:
                    v = times(v, c, e)
            front = times(front, a, b)
    for (k, h), table in out.items():
        assert sum(table[0]) == RADIX * WORD ** (k + h) * 6**h
    return out


@cache
def tail(d, i, l):
    # FastEnd.stageT. Move the finite difference through the two sums.
    return sum((-1) ** (d - t) * comb(d, t) * G.terminal(t, i, l) for t in range(d + 1))


@cache
def second(z, i, l):
    return sum(
        comb(l, j)
        * WORD ** (l - j)
        * sum(
            x * tail(z + d, a, l - j)
            for d, row in enumerate(takes()[i, j])
            for a, x in enumerate(row)
            if x
        )
        for j in range(l + 1)
    )


@cache
def final8(k, h):
    assert k + h <= END
    numerator = sum(
        comb(h, j)
        * sum(
            x * WORD ** (k + h - a) * second(d, a, h - j)
            for d, row in enumerate(takes()[k, j])
            for a, x in enumerate(row)
            if x
        )
        for j in range(h + 1)
    )
    assert numerator >= 0
    return Q(numerator, WORD ** (2 * (k + h)) * RADIX**2 * G.INVOICE_DEN)


@cache
def final4(k, h):
    x = second(0, k, h)
    assert x >= 0
    return Q(x, WORD ** (k + h) * RADIX * G.INVOICE_DEN)


@cache
def early(j, d):
    r, x = factors(36)[j][d]
    coeff = []
    for q in range(d + 1):
        x, v = divmod(x, r)
        coeff.append(Q(factorial(d) * v, 2 * 1024**q))
    assert not x and sum(coeff) > 0
    return tuple(coeff)


@cache
def base(j, a, l):
    D = 1 << (35 - j)
    return (final8(a + 1, l) + (D - 1) * (final8(a, l) + final8(a, l + 1) / 256)) / D


@cache
def pair(j, d):
    stop = 40 if j < 40 else 44
    left, right = templates(j, stop)[d]
    div = 1 << (stop - 1 - j)
    ans = Q(left, div), Q(right, div)
    if stop == 40:
        assert ans == factors(40)[j][d]
    return ans


templates = cache(G.templates)


@cache
def level(j, d, a, r):
    assert d in degrees(j) and 0 <= a and 0 <= r and d + a + r <= 28
    if j < 36:
        v = sum(z * base(j, a, r + q) for q, z in enumerate(early(j, d)) if z)
    else:
        left, right = pair(j, d)
        if j < 40:
            v = left * final4(a, r) + right * final4(a + 1, r)
        else:
            t = G.invoices()
            v = (left * t.get((a, r), 0) + right * t.get((a + 1, r), 0)) / G.INVOICE_DEN
    assert v >= 0
    return ceil(UNIT * v)
