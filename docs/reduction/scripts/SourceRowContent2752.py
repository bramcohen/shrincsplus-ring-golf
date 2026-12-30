"""Count exact Walk row emissions with and without common-content removal."""

import argparse
from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import deck, digits, kind, refined, scale, streams, terms, young


def calls(n, largest):
    if largest <= 2**590:
        return 1
    return 2 if largest < 2**1180 else n + 1


def trial(q, u):
    table = {}
    a = 1
    original = reduced = 0
    for b, prefix in enumerate(streams(u, q), 1):
        if b > 6:
            break
        groups = defaultdict(lambda: defaultdict(int))

        def scatter(k, x, y, tx, ty, word, width, mass, inc, seen):
            for e, l, d in digits(word, q - k - x, q, width):
                rem = min(y, q - k - x - e - l)
                key = k, x, tx, rem, ty if rem else 0, e + l, inc, seen
                groups[key][e] += d * mass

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
            factor = den ** (q - n) * radix ** (q - k - n)
            for e, entry in row.items():
                m, r = divmod(entry, g)
                assert r == 0
                for h, s, t, v in terms(kind(u, b), k, e, n - e, inc, seen):
                    table[h, s, k + n - s, x, rem, t, tx, ty] += g * m * factor * v
        a *= den**q * 8 * radix ** (q + 1)
        assert a * deck(u, b + 1, q) == deck(u, 1, q)
    print(q, u, original, reduced)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("load", type=int, choices=range(6, 29))
    parser.add_argument("--width", type=int, choices=(16, 32, 64), default=16)
    args = parser.parse_args()
    trial(args.load, args.width)
