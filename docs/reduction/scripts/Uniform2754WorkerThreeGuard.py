"""Evaluate the complete late cells H in Uniform2754WorkerThreeDeep.md.

All prices are integer numerators or Fractions. Rows from the C++ evaluator
can be saved and replayed locally. See Uniform2754WorkerThreeGuard.md.
"""

import argparse
import hashlib
import re
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil, comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeDeep as deep

fold = deep.fold
INVOICE_DEN = 1020**5
EXACT = 8
RADIX = 2025
WORD_DEN = 16 * RADIX
DIRECT_DEN = RADIX * WORD_DEN**EXACT
LIMIT = 78
Q = 2048
EXPECTED = "b673ee6605383767dde6cd7f45a6ade8b6b72dd3da80b4937b0164140b62be2d"


@cache
def invoices():
    raw = (fold.SRC / "Alias29PinAllInvoice.lean").read_bytes()
    assert (
        fold.digest(raw)
        == "56b9b9729abec85214023731a8ccc08698846b68449129025c33400b065ab3d5"
    )
    matches = re.findall(rb"\| (\d+),(\d+) => (\d+)", raw)
    values = {}
    for u, v, w in matches:
        i, j = int(u), int(v)
        assert i + j <= 4 and (i, j) not in values
        values[i, j] = int(w) * 1020 ** (4 - i - j)
    assert len(values) == 15
    return values


def bank():
    """Group the four block4 numerators by the number of tested positions."""
    size, targets = fold.bank(3)
    assert size == RADIX and sum(targets.values()) == size
    result = Counter()
    for below, weight in targets.items():
        for mask in range(16):
            # A visited departure may only land on an untested position.
            # The selected interval [lo, hi) is tested by the rank CDF.
            def streak(first, lo, end):
                if mask & (1 << end):
                    return 0
                bits = (1 << end) - (1 << lo)
                slots = 1 << (4 - min(end + 1, 4) + first)
                return slots * below[mask & bits]

            a = sum(streak(0, 0, end) for end in range(4))
            b = streak(0, 0, 4)
            visits = sum(8 * size for i in range(4) if not mask & (1 << i))
            sends = sum(8 * below[mask & (1 << i)] for i in range(4))
            joins = sum(
                streak(i, i + 1, end) for end in range(1, 4) for i in range(end)
            )
            c = visits + sends + joins
            d = sum(streak(i, i + 1, 4) for i in range(4))
            result[mask.bit_count(), a, b, c, d] += weight
    assert sum(result.values()) == 16 * size
    assert result[0, 15 * size, size, 81 * size, 15 * size] == size
    return result


def direct(k, t, blocks):
    """Integer coefficients with denominator DIRECT_DEN, for k+t <= EXACT."""
    assert k + t <= EXACT
    out = [[0] * 5 for _ in range(k + t + 1)]
    for (m, a, b, c, d), count in blocks.items():
        # Expand count (a+bX)^k (c+dX)^t. The m-th forward difference
        # contributes the coefficients of (Y-1)^m on the second axis.
        poly = [count]
        for x, y, power in ((a, b, k), (c, d, t)):
            for _ in range(power):
                poly = [
                    x * value + y * prev
                    for value, prev in zip(poly + [0], [0] + poly, strict=True)
                ]
        for i, value in enumerate(poly):
            for l in range(m + 1):
                out[i][l] += value * comb(m, l) * (-1) ** (m - l)
    assert min(map(min, out)) >= 0
    assert sum(map(sum, out)) == RADIX * WORD_DEN ** (k + t) * 6**t
    factor = WORD_DEN ** (EXACT - k - t)
    return [
        (i, l, w * factor) for i, row in enumerate(out) for l, w in enumerate(row) if w
    ]


def end_count(n):
    if n < 7:
        return (0, 1, 1, 3, 8, 27, 84)[n]
    return 4**n * 280000 // 1048576


@cache
def shape_coeff(n, l):
    if l == 0:
        return int(n == 0)
    return sum(end_count(i) * shape_coeff(n - i, l - 1) for i in range(1, n + 1))


@cache
def terminal(l, i, b):
    # Numerator in units of 1/INVOICE_DEN.
    return sum(
        comb(i, u) * comb(b, v) * w * factorial(b - v) * shape_coeff(b - v, l)
        for (u, v), w in invoices().items()
        if u <= i and v <= b and w
    )


def due40():
    blocks = bank()
    exact = {
        (k, t): direct(k, t, blocks)
        for k in range(EXACT + 1)
        for t in range(EXACT + 1 - k)
    }
    print("Block types", len(blocks), "exact rows", len(exact))

    def word(k, t, b):
        if k + t <= EXACT:
            return sum(w * terminal(l, i, b) for i, l, w in exact[k, t])
        # Each row has mass 6^t. The terminal price is increasing in i.
        return DIRECT_DEN * 6**t * max(terminal(l, k + t, b) for l in range(5))

    def due(k, b):
        return sum(comb(b, t) * word(k, t, b - t) for t in range(b + 1))

    return [[due(k, b) for b in range(LIMIT + 1 - k)] for k in range(LIMIT + 1)]


def due44():
    return [
        [invoices().get((k, b), 0) for b in range(LIMIT + 1 - k)]
        for k in range(LIMIT + 1)
    ]


def shift(values, a, join, fresh):
    """Apply a + join Y + fresh Z by shifting the two input indices."""
    return [
        [
            a * p + join * r + fresh * q
            for p, q, r in zip(row[:-1], row[1:], next_row, strict=True)
        ]
        for row, next_row in zip(values[:-1], values[1:], strict=True)
    ]


def baskets(stop):
    # For every possible pair of old and recent noncenter counts,
    # keep the values needed after any number of additional Y shifts.
    original = values = due40() if stop == 40 else due44()
    table = {}
    for old in range(LIMIT):
        recent_values = values
        for recent in range(LIMIT - old):
            table[old, recent] = tuple(row[0] for row in recent_values)
            recent_values = shift(recent_values, Q + (4 if stop == 44 else 0), 4, 16)
        values = shift(values, Q + int(stop == 44), 1, 1)
    check_prices(stop, original, table)
    return table


def centered(table, stop, j):
    join = Q >> (stop - 1 - j)
    away = Q - join if stop == 40 else Q

    @cache
    def coeffs(c):
        return tuple(comb(c, i) * join**i * away ** (c - i) for i in range(c + 1))

    @cache
    def price(n, a, c):
        v = table[n - a, a - c]
        assert len(v) >= c + 2
        return tuple(sum(w * v[i + b] for i, w in enumerate(coeffs(c))) for b in (0, 1))

    return price


@cache
def selection(n, a, h, z):
    # No center suppression. These are elementary symmetric functions
    # before the common division by Q^d and multiplication by d!.
    assert 0 <= h <= 3 and 0 <= z <= 1 and h + z <= a <= n
    poly = [1] + [0] * 17
    for v in [8] * h + [4] * z + [2] * (a - h - z) + [1] * (n - a):
        for d in range(17, 0, -1):
            poly[d] += v * poly[d - 1]
    return poly


def templates(j, stop):
    # The denominator of both multipliers is 2^(stop-1-j).
    den = 1 << (stop - 1 - j)
    hist = deep.histogram(45 - j)
    assert deep.cross_check(45 - j, hist) == 75
    if stop == 44:
        assert max(hist) == 1 + (1 << (44 - j))
    out = {}
    for d in range(3, 11 if stop == 40 else max(hist) + 1):
        dist = hist[d]
        first = sum(dist.values()) * den
        if stop == 40:
            first = first - dist.get(0, 0) if j < 39 else 0
        second = sum(v << g for g, v in dist.items())
        scale = factorial(d) * (2 if d >= 11 else 1)
        out[d] = (scale * first, scale * second)
    return out


def spec_for(key, ws):
    k, n, j = key
    u, n, j, cut = deep.request(key, ws)
    if n >= 64 and j < 40:
        cut -= 24
    fold.validate_row(u, n, j, cut)
    return u, n, j, cut


def decode(spec, raw):
    u, n, j, cut = spec
    values = list(map(int, raw.split()))
    assert len(values) == j + 1 + 8 * (n + 1) ** 2 and min(values) >= 0
    drops = values[: j + 1]
    assert all(v < 1 << (257 + t) for t, v in enumerate(drops))
    assert cut or not any(drops)
    states = []
    for i, weight in enumerate(values[j + 1 :]):
        if weight:
            c, a = divmod(i // 8, n + 1)
            h, z = divmod(i % 8, 2)
            assert c <= a and h + z <= a and weight < 1 << (258 + j)
            states.append((c, a, h, z, weight))
    return states, fold.loss(u, n, drops)


def price_row(stop, j, n, weight, states, error, price, factors):
    den = INVOICE_DEN * (DIRECT_DEN if stop == 40 else 1)
    unit = weight / ((1 << (256 + stop - 1 - j)) * Q**n * den)
    totals = Counter()
    for c, a, h, z, w in states:
        p, q = price(n, a, c)
        coeffs = selection(n, a, h, z)
        for d, (first, second) in factors.items():
            totals[d] += w * coeffs[d] * (p * first + q * second)
    # Dropped rows need not have the same number of centers as any retained
    # profile. Maximize the two components over all possible center counts.
    lost = Fraction(0)
    if error:
        high = selection(n, n, 3, 1)
        p, q = map(max, zip(*(price(n, n, c) for c in range(n + 1)), strict=True))
        for d, (first, second) in factors.items():
            extra = 2 * error * high[d] * (p * first + q * second)
            lost += extra * unit / Q**d
            totals[d] += extra
    cells = Counter()
    for d, value in totals.items():
        cells[min(d, 11)] += unit * value / Q**d
    return tuple(ceil(cells[d]) for d in range(3, 11 if stop == 40 else 12)), lost


def calculate(ws, plan, lines, detail):
    h = hashlib.sha256()
    rows = {}
    for key, raw in zip(plan, lines, strict=True):
        h.update(raw.encode())
        rows[key] = decode(spec_for(key, ws), raw)
        if len(rows) % 64 == 0:
            print("Decoded", len(rows), "of", len(plan), flush=True)
    assert len(rows) == 256
    print("Joint transcript", h.hexdigest(), flush=True)
    assert h.hexdigest() == EXPECTED
    total = cells = 0
    for stop in (40, 44):
        table = baskets(stop)
        subtotal = 0
        for j in range(stop - 4, stop):
            factors = templates(j, stop)
            price = centered(table, stop, j)
            current = Counter()
            lost = Fraction(0)
            for k, n, date in plan:
                if date != j:
                    continue
                states, error = rows[k, n, j]
                ticks, gap = price_row(
                    stop, j, n, ws[1, k, n], states, error, price, factors
                )
                lost += gap
                cells += len(ticks)
                current.update(dict(enumerate(ticks, 3)))
                detail.append(" ".join(map(str, (k, n, j, *ticks))) + "\n")
            amount = sum(current.values())
            subtotal += amount
            print(
                "Date",
                j,
                "ticks",
                amount,
                "including loss at most",
                ceil(lost),
                "by size",
                *current.values(),
                flush=True
            )
        print("Stop", stop, "ticks", subtotal, flush=True)
        total += subtotal
    assert cells == 2176
    print("Cells", cells, "total ticks", total)
    return total


def check_prices(stop, values, table):
    """Expand the small nonselected products forward and test both shifts."""
    tests = 0
    for j in range(stop - 4, stop):
        price = centered(table, stop, j)
        for n in range(7):
            for a in range(n + 1):
                for c in range(a + 1):
                    poly = {(0, 0): 1}
                    for i in range(n):
                        if i < c:
                            join = Q // 2 ** (stop - 1 - j)
                            fresh = 0
                            away = Q if stop == 44 else Q - join
                        else:
                            join, fresh = (4, 16) if i < a else (1, 1)
                            away = Q if stop == 40 else Q + join
                        result = Counter()
                        for (x, y), w in poly.items():
                            result[x, y] += w * away
                            result[x + 1, y] += w * join
                            result[x, y + 1] += w * fresh
                        poly = result
                    expected = tuple(
                        sum(w * values[x + r][y] for (x, y), w in poly.items())
                        for r in (0, 1)
                    )
                    assert price(n, a, c) == expected
                    tests += 1
    print("Forward products checked", tests)


def run(args):
    fold.validate_sources()
    fold.bounds(43)
    ws = deep.group_weights(deep.main_split())
    plan = sorted((k, n, j) for part, k, n in ws if part == 1 for j in range(36, 44))
    assert len(plan) == 256
    details = []
    if args.source:
        with args.source.open("r", encoding="ascii", newline="") as src:
            total = calculate(ws, plan, src, details)
    else:
        with tempfile.TemporaryDirectory() as work:
            program = Path(work) / "prefix"
            fold.compile_program(program)
            fold.compare(program, centers=True)
            requests = [spec_for(key, ws) for key in plan]
            rows = fold.generate(program, requests, centers=True)
            if args.save:
                with args.save.open("x", encoding="ascii", newline="") as f:

                    def saved():
                        for line in rows:
                            f.write(line)
                            yield line

                    total = calculate(ws, plan, saved(), details)
            else:
                total = calculate(ws, plan, rows, details)
    data = "".join(details).encode("ascii")
    print("Detail", fold.digest(data))
    assert (
        fold.digest(data)
        == "01d1bd9ebc3acc7ff0fa1e023c34080f233bbb98dcadc561bb9157a4dd9ee028"
    )
    assert total == 117446618
    if args.detail:
        with args.detail.open("xb") as out:
            out.write(data)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--source", type=Path, help="replay an existing joint transcript"
    )
    source.add_argument(
        "--save", type=Path, help="save a fresh joint transcript to a new file"
    )
    parser.add_argument(
        "--detail",
        type=Path,
        help="write the 256 groups of ceiling prices to a new file",
    )
    run(parser.parse_args())
