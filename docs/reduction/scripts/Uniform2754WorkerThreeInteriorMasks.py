"""Cross-check every small-count interior mask by a positive union count.

Use the same rank books as InteriorFold. Build resolved masks explicitly
from a helper word and its first divergence. All counts before the final
ceiling are natural numbers, without packing or subset subtraction.
"""

import sys
from collections import Counter
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as fold


def runs(words, target):
    # Each key records the resolved slots and whether the run survives.
    # Activity starts at r = 0 for an entering center or r = day+1.
    ranks = Counter()
    for word, mult in words.items():
        high = sum(1 << d for d in range(4) if word[d] >= target[d])
        ranks[high] += mult
    tables = []
    for r in range(5):
        row = Counter()
        for high, mult in ranks.items():
            won = 0
            for d in range(r, 4):
                # Diverging resolves d. The turns before r and after d are free.
                row[won | (1 << d), 0] += mult << (r + 3 - d)
                won |= high & (1 << d)
            row[won, 1] += mult << r
        assert sum(row.values()) == 16 * sum(words.values())
        tables.append(row)
    return tables


def append_run(prefix, run):
    out = {}
    for (a, h), n in prefix.items():
        for (b, j), weight in run.items():
            key = a | b, h + j
            out[key] = out.get(key, 0) + n * weight
    return out


def counts(book, supports, cutoff):
    words = fold.W.CH.words(book)
    totals = {}
    for target, mult in words.items():
        enter, *arrivals = runs(words, target)
        for support in supports:
            days = [d for d in range(4) if support >> d & 1]
            extra = sum((arrivals[d] for d in days), Counter())
            for forced in [-1] + days:
                prefix = {(0, 0): mult}
                if forced >= 0:
                    prefix = append_run(prefix, arrivals[forced])
                for c in range(cutoff):
                    v = prefix
                    for m in range(5 if days else 1):
                        key = support, forced, c, m
                        totals.setdefault(key, Counter()).update(v)
                        if m < 4 and days:
                            v = append_run(v, extra)
                    if c + 1 < cutoff:
                        prefix = append_run(prefix, enter)
    return totals


def check(book, supports, cutoff):
    radix, _, after = fold.W.sizes(book)
    assert sum(fold.W.CH.words(book).values()) == radix
    fields = 0
    for (support, forced, c, m), v in counts(book, supports, cutoff).items():
        n = c + m + int(forced >= 0)
        base = radix * (16 * radix) ** n
        assert sum(v.values()) == base * support.bit_count() ** m
        denominator = base * 4096**m * factorial(m)
        original = fold.masks(book, support, forced)
        for h in range(min(n, after) + 1):
            packed, _ = original[c, h, m]
            for unresolved in range(16):
                # Complement after taking the union over all runs.
                x = v[15 ^ unresolved, h] * 2**320
                y = (packed >> (unresolved * fold.R.FIELD)) & fold.R.MASK
                assert (y - 1) * denominator < x <= y * denominator
                fields += 1
    print("Book", book, "fields", fields, flush=True)
    return fields


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    # Block zero supports no arrival, the next starts at date 7, 6 or 5.
    cases = ((0, [0], 29), (1, [8, 12, 14], 7), (2, [15], 4), (3, [15], 4))
    total = sum(check(*case) for case in cases)
    assert total == 56_640
    print("Mask fields", total)
