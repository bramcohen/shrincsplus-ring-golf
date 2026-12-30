"""Count exact Walk row emissions with and without common-content removal."""

import argparse
from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import deck, digits, kind, refined, scale, streams, terms, young


def mass(u, b, n, y, z, ty, tz):
    """Evaluate the block at E = L = 1."""
    den, num = scale(u, b)
    early = late = 1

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


def measure(table, u, b, q):
    buckets = defaultdict(list)
    for (i, k, x, y, z, tx, ty, tz), m in table.items():
        buckets[i, k, x, y, tx, ty].append((z, tz, m))
    totals = [0] * 6
    counts = [0] * 3
    for (_, k, x, y, _, ty), zs in buckets.items():
        n = q - k - x
        slots = (n + 1) * (n + 2) // 2
        counts[0] += slots * len(zs)
        counts[1] += slots
        scales = [mass(u, b, n, y, z, ty, tz) for z, tz, _ in zs]
        g = gcd(*(w for _, _, w in zs)) or 1
        for j, d in enumerate((1, g)):
            bits = sum(v * (w // d) for v, (_, _, w) in zip(scales, zs)).bit_length()
            totals[2+j] += slots * bits
            totals[4+j] += bits * len(zs) * (1 + (q + 1) * n)
        totals[0] += slots * sum(v.bit_length() for v in scales)
        totals[1] += sum(v.bit_length() for v in scales) * (1 + (q + 1) * n)
        counts[2] += len(zs)
    print(q, u, b, counts, totals, flush=True)


def calls(n, largest):
    if largest <= 2**590:
        return 1
    return 2 if largest < 2**1180 else n + 1


def trial(q, u, profile=False, wide=False):
    table = {}
    a = 1
    original = reduced = 0
    counts = [0] * 6
    for b, prefix in enumerate(streams(u, q), 1):
        if b > 6:
            break
        groups = defaultdict(lambda: defaultdict(int))

        def scatter(k, x, y, tx, ty, word, width, mass, inc, seen):
            for e, l, d in digits(word, q - k - x, q, width):
                rem = min(y, q - k - x - e - l)
                key = k, x, tx, rem, ty if rem else 0, e + l, inc, seen
                groups[key][e] += d * mass

        if profile:
            measure(table, u, b, q)
        for (inc, k, x, y, z, tx, ty, tz), mass in table.items():
            word = refined(u, b, q - k - x, y, z, ty, tz, q)
            scatter(k, x, y, tx, ty, word, 16 * q, mass, inc, 1)
        for k, x, y, tx, ty, word, width in young(u, b, prefix, q):
            scatter(k, x, y, tx, ty, word, width, a, 0, 0)

        table = defaultdict(int)
        den, _ = scale(u, b)
        radix = 16 * (255 if b == 1 else 1445)
        for (k, x, tx, rem, ty, n, inc, seen), row in groups.items():
            g = gcd(*row.values())
            if not g:
                continue
            largest = max(row.values())
            original += calls(n, largest)
            reduced += calls(n, largest // g)
            if wide:
                call_count = calls(n, largest // g)
                big = largest // g >= 2**1180
                counts[0] += 1
                counts[1] += big
                counts[2] += 1 if big else call_count
                counts[3] += (k + n + 1) * call_count
                counts[4] += (k + n + 1) * (1 if big else call_count)
                counts[5] = max(counts[5], (largest // g).bit_length())
            factor = den ** (q - n) * radix ** (q - k - n)
            for e, entry in row.items():
                m, r = divmod(entry, g)
                assert r == 0
                for h, s, t, v in terms(kind(u, b), k, e, n - e, inc, seen):
                    table[h, s, k + n - s, x, rem, t, tx, ty] += g * m * factor * v
        a *= den**q * 8 * radix ** (q + 1)
        assert a * deck(u, b + 1, q) == deck(u, 1, q)
    print(q, u, original, reduced)
    if wide:
        print(q, u, *counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("load", type=int, choices=range(6, 29))
    parser.add_argument("--width", type=int, choices=(16, 32, 64), default=16)
    parser.add_argument("--profile", action="store_true")
    parser.add_argument("--wide", action="store_true")
    args = parser.parse_args()
    trial(args.load, args.width, args.profile, args.wide)
