"""Stream the exact common-denominator calculation and compare the published bounds."""
import argparse
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from RetainForward2752 import deck, digits, kind, refined, scale, streams, terminal_fees, terms, young
from RetainUpperTarget2752 import read


def tables(q, u, inspect_groups=None):
    """Merge contributions at the common stage-one denominator."""
    prefix = list(streams(u, q))
    extra = 1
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

        if inspect_groups is not None:
            inspect_groups(b, group)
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
        extra *= unit
        table = {k: a for k, a in rows.items() if a}
        peak = max(map(int.bit_length, table.values()), default=0)
        print("stage", u, b, "groups", len(group), "states", len(table), "maxbits", peak, flush=True)

    for w, a in prefix[6].items():
        if a:
            table[(2, *w)] = extra * a
    return table


def exact(q, u, fee, inspect_groups=None):
    table = tables(q, u, inspect_groups)
    total = sum(m * fee(*s) for s, m in table.items())
    return total


def check(q, upper):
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

    for u, (m, e) in zip((16, 32, 64), upper[q], strict=True):
        score = exact(q, u, fee)
        gap = (m << e) - score
        assert score > 0 and gap >= 0
        print("load", q, "width", u, "gap bits", gap.bit_length(), "numerator", score, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6, 16))
    parser.add_argument("--bills", type=Path, default=here / "Uniform2754WorkerThreeWalkBill2752.py")
    args = parser.parse_args()
    check(args.q, read(args.bills))
