"""Small exact-integer trial of the refined, rescaled forward recurrence."""

import argparse
import sys
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixFlow import young
from Uniform2754WorkerThreeSixInputs import deck, scale, weight
from Uniform2754WorkerThreeSixPrefix import D, streams
from Uniform2754WorkerThreeSixRank import kind
from Uniform2754WorkerThreeWalk import terms
from Uniform2754WorkerThreeWalkFees import terminal_fees


@cache
def refined(u, b, n, y, z, ty, tz, q):
    """RefinedGate.integerBlock in radix 2^(16q), n = q-k-x."""
    den, num = scale(u, b)
    early = 1 << (16 * q)
    late = early ** (q + 1)
    assert n >= y + z and (1 + 16 * (den // 2048)) ** q < early

    def factor(age, tag, c):
        if tag == 3 and c == 2:
            c = 1
        if age == 2:
            a, h = (2 * c if c == 4 else 0), 2 * c
        else:
            a, h = 2 * c, 2
        return 1 + a * (den // 4096) * early + h * (den // 4096) * late

    result = (1 + num * (early + late)) ** (n - y - z)
    for age, tag, size in ((2, ty, y), (3, tz, z)):
        erased = 2 if tag == 3 else tag
        count = min(erased, size)
        bonus = int(erased == 2)
        assert bonus <= count
        result *= factor(age, tag, 1) ** (size - count)
        result *= factor(age, tag, 2) ** (count - bonus)
        result *= factor(age, tag, 4) ** bonus
    return result


def digits(word, n, q, bits):
    mask = (1 << bits) - 1
    for late in range(n + 1):
        for early in range(n + 1 - late):
            value = (word >> (bits * (early + (q + 1) * late))) & mask
            if value:
                yield early, late, value


def forward(q, u, bits, fee):
    """Round once per nonempty target state after merging all sources."""
    prefix = list(streams(u, q))
    extra = 1 << (bits - 192)
    assert D * extra == 1 << bits
    table = {}
    for b in range(1, 7):
        group = defaultdict(int)

        def insert(k, x, y, tx, ty, word, width, amount, inc, seen):
            n = q - k - x
            for e, l, d in digits(word, n, q, width):
                rem = min(y, n - e - l)
                key = (k, x, tx, rem, ty if rem else 0, e, l, inc, seen)
                group[key] += d * amount

        for (inc, k, x, y, z, tx, ty, tz), a in table.items():
            word = refined(u, b, q - k - x, y, z, ty, tz, q)
            insert(k, x, y, tx, ty, word, 16 * q, a, inc, 1)
        for k, x, y, tx, ty, word, width in young(u, b, prefix[b - 1], q):
            insert(k, x, y, tx, ty, word, width, extra, 0, 0)

        rows = defaultdict(int)
        den, _ = scale(u, b)
        radix = 16 * (255 if b == 1 else 1445)
        for (k, x, tx, rem, ty, e, l, inc, seen), a in group.items():
            c = k + e + l
            a *= den ** (q - e - l) * radix ** (q - c)
            for h, s, t, v in terms(kind(u, b), k, e, l, inc, seen):
                rows[h, s, c - s, x, rem, t, tx, ty] += a * v
        unit = den**q * 8 * radix ** (q + 1)
        assert unit * deck(u, b + 1, q) == deck(u, b, q)
        table = {k: (a + unit - 1) // unit for k, a in rows.items() if a}
        peak = max(map(int.bit_length, table.values()), default=0)
        print("stage", u, b, "groups", len(group), "states", len(table), "maxbits", peak)

    for w, a in prefix[6].items():
        if a:
            table[(2, *w)] = extra * a
    total = sum(m * fee(*s) for s, m in table.items())
    return weight(u, q) * Fraction(total, (1 << bits) * deck(u, 7, q))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=(6, 9))
    parser.add_argument("bits", nargs="*", type=int, choices=(192, 224, 256, 320))
    args = parser.parse_args()
    q = args.q
    minimum, collect = terminal_fees(q)

    @cache
    def fee(offset, k, x, y, z, tx, ty, tz):
        n = q - k - x
        word = refined(16, 7, n, y, z, ty, tz, q)
        return sum(
            g * 4096 ** (q - e - l) * 23120 ** (q - k - e - l)
            * collect(k, e, l, offset, x, y, z, tx, ty, tz)
            for e, l, g in digits(word, n, q, 16 * q)
            if k + e + l <= q - minimum
        )

    expected = {6: (218599, 13499, 111, 232208), 9: (30398747, 2383077, 19227, 32801050)}
    for bits in args.bits or [192]:
        prices = [forward(q, u, bits, fee) for u in (16, 32, 64)]
        row = tuple(ceil(v * 10**9) for v in [*prices, sum(prices)])
        print("load", q, "bits", bits, "widths and joint", *row, flush=True)
        assert row == expected[q]


if __name__ == "__main__":
    main()
