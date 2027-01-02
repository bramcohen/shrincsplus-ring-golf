"""Test unrounded intermediate pages on the existing late direct recurrence."""
from collections import Counter
from functools import cache
from math import ceil, comb
from pathlib import Path
import re
import subprocess
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from types import SimpleNamespace
from late_direct_six import I, S, bound, common, replay
from late_direct_rate_layout import decode, key_of, tri

PIN = "2a3215ed5da29177fb4c67402fa3bcd2501de380"


def literals(text):
    return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", text)]


def field(words, bits, i):
    return words[i >> 8] >> (bits * (i % 256)) & ((1 << bits) - 1)


def source(name):
    return subprocess.check_output(["git", "show", PIN + ":src/" + name + ".lean"]).decode()


def read_banks():
    fine, pool = source("LateDirectTables").split("def poolTable")
    tables = [tuple(map(literals, text.split("body j :="))) for text in (fine, pool)]

    class Rows:
        def __init__(self, family, pooled):
            self.family = family
            self.pooled = pooled

        @cache
        def get(self, key, default):
            f = self.family
            heads, body = tables[self.pooled]
            result = []
            for o in range(2):
                for tag in ([0, 2] if not self.pooled and f < 6 else [0]):
                    idx = key_of(f, self.pooled, key, o, tag)
                    h = field(heads, 28, idx)
                    start = (h >> 5) & 31
                    for offset in range(h & 31):
                        v = decode(field(body, 21, (h >> 10) + offset))
                        if v:
                            s = start + offset
                            assert s <= sum(key[1:])
                            result.append((o, s, v) if self.pooled or f >= 6 else (o, s, tag, v))
            return result or default

    return {f: SimpleNamespace(radix=255 if f < 4 else 1445 if f == 4 else replay.R.R,
                               fine=Rows(f, False), pool=Rows(f, True)) for f in range(10)}


def read_level():
    offsets, values = map(literals, source("LateDirectLevelData").split("values j :="))

    @cache
    def level(p, d, a, r):
        assert 32 <= p < 44 and 0 <= d < 18 and a + r + d <= 28
        j = field(offsets, 15, 18*(p-32) + d)
        x = field(values, 23, j + tri(a+r) + a)
        q = x >> 15
        return min((1 << 224)-1, x if q < 2 else (32768 + x % 32768) << (q-1))
    return level


def solve(n, deck):
    counts = Counter()

    def step(u, b, following):
        def counted(key, f):
            @cache
            def at(*args):
                counts[b, key] += 1
                return f(*args)
            return at
        return tuple(counted(i, f) for i, f in enumerate(S.advance(n, u, b, deck, following)))

    suffix = None
    for b in range(10, 1, -1):
        suffix = step(16, b, suffix)
    amounts = []
    for u in (16, 32, 64):
        root = step(u, 0, step(u, 1, suffix))[0]
        amounts.append(sum(comb(n, k) * (u-1)**(n-k) * root(0, 3, k, 0, 0, 0, 0)
                           for k in range(n+1)))
    return amounts, counts


def reference(deck):
    """Recover the published q=28 field using the rounded high-load path."""
    import late_direct_six as six
    original = I.V.pool_table
    bills = {(28, b, t): {} for b in range(8, 11) for t in (0, 1)}

    def upper(p, n):
        return {q: six.quantized(x, 14) if x else 0 for q, x in original(p, n).items()}

    def book(n, dates, data):
        return six.invoices.store(n, dates, data, bills)

    with patch.object(I.V, "pool_table", upper), patch.object(I, "prices", book), \
            patch.object(six.invoices, "prices", common.prices), \
            patch.object(S, "advance", six.advance), patch.object(six.tags, "limits", six.limits):
        amounts, _, visits = six.tags.solve(28, deck)
    return [amounts[u] for u in (16, 32, 64)], visits


def ticks(fees, n, amounts):
    expected = [int(row.split(",")[n-1])
                for row in re.findall(r"\| [012] => \[([^\]]+)\]", fees.split("def ticks")[1])]
    units = replay.E.weights(tuple((k, n) for k in range(3)))
    actual = []
    for k, amount in enumerate(amounts):
        u = 16 << k
        divisor = u**n * 4096**n * (4 * replay.R.T.WORD**(n+1) * (2**72 * 2048**n))
        actual.append(ceil(units[u, n] * amount / divisor))
    print("ticks", n, actual, expected, flush=True)
    assert len(expected) == len(actual) == 3
    assert all(x <= y for x, y in zip(actual, expected))


def main():
    fees = subprocess.check_output(["git", "show", PIN + ":src/LateDirectSixFees.lean"]).decode()
    table = fees.split("def ticks")[0]
    targets = [int(re.findall("0x[0-9a-f]+", row)[-1], 16)
               for row in re.findall(r"\| [012] => \[([^\]]+)\]", table)]
    assert len(targets) == 3
    deck = read_banks()
    with patch.object(I.V.T, "level", read_level()), \
            patch.object(I, "prices", common.prices), patch.object(common, "mass", bound):
        reference_values, visits = reference(deck)
        print("reference", [x == t for x, t in zip(reference_values, targets)], sum(visits), flush=True)
        assert reference_values == targets
        ticks(fees, 28, reference_values)
        amounts, counts = solve(28, deck)
        ticks(fees, 28, amounts)
    print("visits", sum(counts.values()), [counts[b, 0] for b in range(11)])
    print("pool", [counts[b, 1] for b in range(11)])
    print("ppm below", [(t-a)*10**6//t for a, t in zip(amounts, targets, strict=True)])
    assert all(a <= t for a, t in zip(amounts, targets, strict=True))


if __name__ == "__main__":
    main()
