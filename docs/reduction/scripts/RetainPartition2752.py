"""Check each exact Walk numerator using disjoint ordinary source slices."""
import argparse
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from RetainNumerators2752 import deck, digits, kind, read, refined, scale, streams, young
from RetainPanelNumerators2752 import WIDTHS, terminal_fees
from RetainTerminalTail2752 import by_count
from RetainRankSeries2752 import ordinary


def arrivals(u, b, q):
    """Decode by diagonal, keeping only a bounded number of expanded rows."""
    size = 2 * q

    @lru_cache(maxsize=4096)
    def lookup(n, y, z, ty, tz):
        w = refined.__wrapped__(u, b, n, y, z, ty, tz, q)
        raw = w.to_bytes((w.bit_length() + 7) // 8, "little")
        rows = []
        for r in range(n + 1):
            row = []
            for e in range(r + 1):
                start = size * (e + (q + 1) * (r - e))
                d = int.from_bytes(raw[start:start + size], "little")
                if d:
                    row.append((e, d))
            rows.append(row)
        return rows

    return lookup


def tables(q, u):
    prefix = list(streams(u, q))
    extra = 1
    table = {}
    for b in range(1, 7):
        lookup = arrivals(u, b, q)
        old = defaultdict(list)
        while table:
            (inc, k, x, y, z, tx, ty, tz), amount = table.popitem()
            old[x, tx].append((inc, k, y, z, ty, tz, amount))
        fresh = defaultdict(list)
        for k, x, y, tx, ty, word, width in young(u, b, prefix[b - 1], q):
            fresh[x, tx].append((k, y, ty, word, width))
        den, _ = scale(u, b)
        radix = 16 * (255 if b == 1 else 1445)
        factors = [[den ** (q - r) * radix ** (q - k - r)
                    for r in range(q - k + 1)] for k in range(q + 1)]
        peak = count = 0
        for x, tx in sorted(old.keys() | fresh.keys()):
            group = defaultdict(int)
            for inc, k, y, z, ty, tz, amount in old.pop((x, tx), ()):
                n = q - k - x
                for r, row in enumerate(lookup(n, y, z, ty, tz)):
                    rem = min(y, n - r)
                    tag = ty if rem else 0
                    for e, d in row:
                        group[k, rem, tag, e, r - e, inc, 1] += d * amount
            for k, y, ty, word, width in fresh.pop((x, tx), ()):
                n = q - k - x
                for e, l, d in digits(word, n, q, width):
                    rem = min(y, n - e - l)
                    group[k, rem, ty if rem else 0, e, l, 0, 0] += d * extra
            peak = max(peak, len(group))
            count += len(group)
            rows = defaultdict(int)
            for (k, rem, tag, e, l, inc, seen), a in group.items():
                c = k + e + l
                a *= factors[k][e + l]
                for h, s, t, v in ordinary(q, kind(u, b), k, e, l, inc, seen):
                    rows[h, s, c - s, x, rem, t, tx, tag] += a * v
            table.update((key, a) for key, a in rows.items() if a)
            del group, rows
        lookup.cache_clear()
        unit = den**q * 8 * radix ** (q + 1)
        assert unit * deck(u, b + 1, q) == deck(u, b, q)
        extra *= unit
        print("stage", u, b, "groups", count, "slice", peak, "states", len(table), flush=True)
    for w, a in prefix[6].items():
        if a:
            table[(2, *w)] = extra * a
    return table


def panel(q, c, states, lookup, minimum=None):
    if minimum is None:
        minimum, _ = terminal_fees(q)
    collect = by_count(q, c, minimum)
    assert c <= q - minimum
    partial = [[0] * (c + 1) for _ in WIDTHS]
    for (off, k, x, y, z, tx, ty, tz), masses in states.items():
        r = c - k
        n = q - k - x
        if not 0 <= r <= n:
            continue
        subtotal = sum(d * collect(k, e, r - e, off, x, y, z, tx, ty, tz)
                       for e, d in lookup(n, y, z, ty, tz)[r])
        if subtotal:
            for row, mass in zip(partial, masses, strict=True):
                row[r] += mass * subtotal
    return [23120 ** (q - c) * sum(a * 4096 ** (q - r) for r, a in enumerate(row))
            for row in partial]


def check(q, upper):
    states = {}
    for i, u in enumerate(WIDTHS):
        output = tables(q, u)
        while output:
            key, mass = output.popitem()
            states.setdefault(key, [0] * len(WIDTHS))[i] = mass
    minimum, _ = terminal_fees(q)
    totals = [0] * len(WIDTHS)
    lookup = arrivals(16, 7, q)
    for c in range(q - minimum + 1):
        for i, value in enumerate(panel(q, c, states, lookup, minimum)):
            totals[i] += value
        print("panel", c, "complete", flush=True)
    for u, score, (m, e) in zip(WIDTHS, totals, upper[q], strict=True):
        gap = (m << e) - score
        assert score > 0 and gap >= 0
        print("load", q, "width", u, "gap bits", gap.bit_length(), "numerator", score, flush=True)
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6, 29))
    parser.add_argument("--bills", type=Path, default=here / "Uniform2754WorkerThreeWalkBill2752.py")
    args = parser.parse_args()
    check(args.q, read(args.bills))
