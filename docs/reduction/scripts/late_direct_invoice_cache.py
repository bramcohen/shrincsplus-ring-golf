"""Check outward-rounded terminal invoices and measure a shared index."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_tags import estimate
from late_direct_middle import I, LEVEL_BITS, S, advance, prices, quantized, replay, reuse, solve
from late_direct_interleave import blocks, directory, field, rank
from late_direct_rate_layout import compact, decode

BITS = 19


def store(n, dates, deck, record):
    unit = 1 << (38*n-151)
    b = dates[0]//4

    def wrap(f, kind):
        @cache
        def entry(*q):
            v = f(*q)
            x = (v+unit-1)//unit
            shift = max(0, (x-1).bit_length()-12)
            code = (shift << 11) + ((x-1) >> shift) + 1
            assert 0 <= code < 1 << BITS
            y = decode(code)
            assert v <= y*unit and y == (quantized(x, 12) if x else 0)
            record[n, b, kind][q] = code
            return y*unit

        return entry

    fine, pool = prices(n, dates, deck)
    return wrap(fine, 0), wrap(pool, 1)


def measure(stored, bills):
    idx = directory(stored)
    seen = {}
    sets = {}
    pool = actual = slots = 0
    for (n, b, kind), rows in bills.items():
        if kind:
            values = [rows.get((i, k, d-k), 0)
                      for d in range(n+1) for k in range(d+1) for i in (0, 1)]
            body = blocks(values, BITS)
            for (i, k, r), x in rows.items():
                d = k+r
                assert field(body, BITS, d*(d+1)+2*k+i) == x
            pool += len(rows)
            slots += len(values)
        else:
            positions = {}
            for (i, k, x, y, z, t), value in rows.items():
                state = i, 3, k, x, y, z, t
                j = rank(idx, n, b, state)
                assert j not in positions
                positions[j] = value
                seen.setdefault(j, n)
            sets[n, b] = positions
            actual += len(rows)
    order = sorted(seen, key=lambda j: (seen[j], j))
    assert len(order) < 4096
    codes = [0]*idx[0]
    for j, r in enumerate(order):
        codes[r] = j+1
    index = blocks(codes, 12)
    for positions in sets.values():
        length = max(codes[j] for j in positions)
        body = blocks([positions.get(r, 0) for r in order[:length]], BITS)
        for j, value in positions.items():
            assert field(body, BITS, field(index, 12, j)-1) == value
        slots += length
    print("Kept", actual, "pool", pool, "slots", slots, "directory", idx[0],
          "digits", (BITS*slots+12*idx[0]+3)//4)


def rate_size(deck):
    rows = compact(deck)
    sizes = Counter()
    for f, row in rows.items():
        for key, values in row.fine.items():
            if f == 0 or sum(key[1:]) <= (6 if f < 6 else 8):
                sizes["fine"] += len(values)
        for key, values in row.pool.items():
            if f != 9 or sum(key[1:]) < 9:
                sizes["pool"] += len(values)
    print("Rates", dict(sizes), "body digits", (21*sum(sizes.values())+3)//4)


def main(deck):
    rate_size(deck)
    _, caps, units = replay.costs()
    upper = reuse(deck)
    exact = I.V.T.level
    stored = {}
    bills = {(n, b, t): {} for n in range(7, 29) for b in range(8, 11) for t in (0, 1)}

    @cache
    def level(j, d, a, r):
        x = exact(j, d, a, r)
        return quantized(x, LEVEL_BITS) if x else 0

    def book(n, dates, data):
        return store(n, dates, data, bills)

    high = cells = 0
    worst = Fraction(0)
    with patch.object(I, "prices", book), patch.object(I.V.T, "level", level), \
            patch.object(S, "advance", advance):
        for n in range(7, 29):
            amounts, stored[n], _ = solve(n, upper)
            ratio = max(Fraction(x, caps[u, n]) for u, x in amounts.items())
            worst = max(worst, ratio)
            high += sum(ceil(units[u, n]*x) for u, x in amounts.items())
            cells += len(amounts)
            print(n, "margin ppm", (1-ratio)*10**6//1, flush=True)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    print("Worst ppm", (1-worst)*10**6//1, "high", high, "total", total,
          "spare", 1144*2**20-total)
    measure(stored, bills)
    estimate(stored)
    assert cells == 66 and worst < 1 and total <= 1144*2**20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
