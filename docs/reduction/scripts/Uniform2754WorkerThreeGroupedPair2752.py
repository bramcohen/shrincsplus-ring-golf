"""Evaluate the grouped joint bound with two width-specific steps and an empty rear lane.

Each row gives the load, ceiling in millionths of one µG, and numerator at 2^512.
The replay takes all its inputs from the project sources.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import comb, factorial, lcm, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainSat2752 as sat
from Uniform2754WorkerThreeSixInputs import WIDTHS, weight


BITS = 512
X = 1 << BITS
Q = 1 << 500
ROW_DIGEST = "010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3"


def first_two(q, root, first, tags):
    """Pool after pricing free selections at step two, before the common lane."""
    prices = [weight(u, q) for u in WIDTHS]
    common = lcm(*(w.denominator for w in prices))
    pooled = defaultdict(int)
    for u, price in zip(WIDTHS, prices, strict=True):
        mult = int(common * price) * (64 // u) ** q
        # Terms in the root retain the power of u-1 on the free positions.
        state = defaultdict(int)
        for lit in range(1, q + 1):
            for n in range(min(q - lit, 25) + 1):
                mass = mult * comb(q, lit) * comb(q - lit, n) * u**n
                mass <<= 8 * (25 - n)
                for k in range(lit + 1):
                    for tag in range(1 + min(1, lit - k)):
                        v = mass * root[lit, k, tag]
                        if v:
                            for j in range(k + n + 1):
                                for f, a in enumerate(first[u, k + n, n, j]):
                                    if a:
                                        state[j, k + n - j, lit - k, f, tag] += v * a
        for key, z in state.items():
            k, i, g, f, m = key
            free = q - k - i - g
            for e in range(min(25, free) + 1):
                pooled[key, e] += z * comb(free, e) * u**e * (u - 1) ** (free - e)

    out = defaultdict(int)
    for ((k, i, g, f, m), e), z in pooled.items():
        for t, r, mul in sat.picks(g, m):
            n = t + e
            if n > 25:
                continue
            a = k + n
            v = z * mul << (8 * (25 - n))
            for j in range(a + 1):
                for b, x in enumerate(tags[a, n, t, j]):
                    if x:
                        out[j, a - j, i, g - t, b, f, m - r] += v * x
    den = common * 64**q * Q << 432
    return {s: sat.up(x, den) for s, x in out.items()}


def early(q, source):
    state = first_two(q, *source[:3])
    for num, den in ((31, 30), (481, 480), (1, 1), (1, 1)):
        state = sat.advance(q, state, source[2], num, den)
    return state


def grouped(q, state):
    """Choose r older positions, then choose n of these for seven."""
    mixed = defaultdict(int)
    for (k, i, g, c, f, m, h), z in state.items():
        free = q - k - i - g - c
        for r, x in enumerate(sat.old_polynomial(g + c, m + h, free, 1, 1)):
            mixed[k, i, f, r] += z * x
    out = defaultdict(int)
    for (k, i, f, r), z in mixed.items():
        for n in range(min(25, r) + 1):
            v = comb(r, n) * z
            for a, x in enumerate(sat.old_polynomial(i, f, 0, 1, 1)):
                out[k + n, n, r - n + a, i - a] += v * x
    return out


def pack(coefficients, bound):
    total = 0
    for i, x in enumerate(coefficients):
        assert 0 <= x < 1 << bound
        total += x << (BITS * i)
    return total


def align(x, shift):
    return sat.up(x, 1 << shift) if shift > 0 else x << -shift


def left_sums(q, k, front):
    """Sum over the overlap r at fixed p and remaining front degree d."""
    raw = []
    for row in front:
        by_key = defaultdict(list)
        for (n, h), x in row.items():
            for r in range(h + 1):
                by_key[n - r, r].append((h - r, comb(h, r) * x))
        raw.append(by_key)
    for p in range(q - k + 1):
        for d in range(p + 1):
            # The rear degree e = p - d + s crosses 12 at boundary.
            boundary = min(k + 1, max(0, 13 - (p - d)))
            for big, orders, marks in (
                (False, range(min(12, p) - d + 1), range(boundary)),
                (True, range(max(0, 13 - d), p - d + 1), range(boundary)),
                (True, range(p - d + 1), range(boundary, k + 1)),
            ):
                if not orders or not marks:
                    continue
                out = Counter()
                for r in orders:
                    choices = perm(p - d, r) << (42 * (p - r))
                    for t, x in raw[big].get((d, r), ()):
                        out[t] += x * choices
                if out:
                    yield p, d, big, marks, tuple(out.items())


def price_rows(left, right):
    rows = {}
    for p, d, big, marks, items in left:
        for s in marks:
            suffix = right[big].get((p - d + s, s))
            if suffix:
                row = rows.setdefault((s, p), [0] * (s + p + 1))
                for t, x in items:
                    for u, y in suffix:
                        row[t + u] += x * y
    charges = {}
    for (s, p), row in rows.items():
        shift = 93 * p + 48 * s - 64
        charges[s, p] = pack(
            (align(factorial(p) * x, shift - 8 * y) for y, x in enumerate(row)), 94
        )
    return charges


def plain(q, k, front):
    """With empty rear, s=0 and the overlap vanishes."""
    out = {}
    for p in range(q - k + 1):
        row = front[p > 12]
        out[p] = pack(
            (align(factorial(p) * row.get((p, y), 0), 51 * p - 64 - 8 * y)
             for y in range(p + 1)), 94
        )
    return out


def price_inputs(q):
    books = [sat.prepare(q, big, nonempty=True) for big in range(1 + int(q > 12))]
    rears = defaultdict(list)
    for _, right in books:
        assert right[0] == {(0, 0, 0): 1}
        for v, tab in right.items():
            part = defaultdict(list)
            for (e, s, u), x in tab.items():
                if x:
                    part[e, s].append((u, x))
            rears[v].append(part)
    for k in range(q + 1):
        charges = {}
        for m in range(16 if k < 5 else 1):
            front = [f[k, m] for f, _ in books]
            left = list(left_sums(q, k, front))
            for idx, right in rears.items():
                if (m == 0) == (idx == -1):
                    charges[m, idx] = price_rows(left, right)
            if m == 0:
                empty = plain(q, k, front)
        yield k, charges, empty


def terminal(q, last, table, mask):
    """Reverse the price rows and multiply by the hot factors."""
    starts = []
    for c in range(min(q, 6) + 1):
        col = [sat.up(x << 74, sat.moments.DEN << (8 * i))
               for i, x in enumerate(table[c][:q - c + 1])]
        starts.append(pack(reversed(col), 75) << (BITS * c))
    right = {}
    for h in range(q + 1):
        basis = [((start * (8 + 8 * X) ** (h - c)) << (3 * c)) & mask
                 for c, start in enumerate(starts) if c <= h]
        for b in range(min(25, h) + 1):
            row = [0] * 16
            for c, term in enumerate(basis):
                for v, x in enumerate(last.get((h, b, c), ())):
                    assert 0 <= x < 1 << 33
                    row[v] += term * x
            right[h, b] = [z & mask for z in row] + [sum(row[1:]) & mask]
    return right


def left_rows(q, k, j, charge, g, masks, basis):
    lanes = defaultdict(list)
    for n in range(min(k, 25) + 1):
        row = charge[k, n, j]
        assert row[0] == 0 and max(row) < 1 << 34
        if sum(row):
            lanes[0].append((n, sum(row) << (8 * (25 - n))))
        if k < 5:
            for m, z in enumerate(row):
                if z:
                    lanes[m].append((n, z << (8 * (25 - n))))
    out = {}
    for m in masks:
        for d in range(q - k + 1):
            z = 0
            for l, factor in enumerate(basis[q - k - d]):
                v = sum(x * g.get((k, n, d, l), 0) for n, x in lanes[m])
                w = sat.up(v, 1 << 232)
                assert 0 <= w < 1 << 111
                z += factor * w
            out[m, d] = z
    return out


def contract(q, charge, last, table, g, panels):
    mask = X ** (q + 1) - 1
    right = terminal(q, last, table, mask)
    low = [(8 + X) ** i for i in range(q + 1)]
    medium = [(8 + 4 * X) ** i for i in range(q + 1)]
    basis = [[low[d - l] * medium[l] for l in range(d + 1)] for d in range(q + 1)]
    result = 0
    for k, charges, empty in panels:
        masks = range(16 if k < 5 else 1)
        for j in range(k + 1):
            a = k - j
            scale = [(perm(a, s) << (2 * (a - s))) * medium[a - s] for s in range(a + 1)]
            left = left_rows(q, k, j, charge, g, masks, basis)

            @cache
            def fee(m, key, p):
                row = charges[m, key]
                return sum(z * row.get((s, p), 0) for s, z in enumerate(scale))

            for d in range(q - k + 1):
                for b in range(min(25, d) + 1):
                    h = j + b
                    p = d - b
                    lanes = right[h, b]
                    if k >= 5 or h >= 6:
                        # Keep the empty rear outside the maximum over nonempty rears.
                        tail = lanes[0] * scale[0] * empty[p] + lanes[16] * fee(0, -1, p)
                        z = left[0, d] * (tail & mask)
                    else:
                        z = 0
                        for m in sat.MASKS:
                            if left[m, d]:
                                tail = sum(lanes[v] * fee(m, sat.rear_id(v, h), p)
                                           for v in range(16) if lanes[v])
                                z += left[m, d] * (tail & mask)
                    digit = (z >> (BITS * q)) & (X - 1)
                    shift = 202 + 8 * b + 2 * a + 3 * q - p
                    assert 0 <= shift <= 512
                    result += (comb(d, b) * digit) << (512 - shift)
            fee.cache_clear()
    return result


def dimensions(q, panels, totals):
    for k, charges, empty in panels:
        totals["ordinary_fees"] += sum(map(len, charges.values()))
        totals["empty_fees"] += len(empty)
        for j in range(k + 1):
            for d in range(q - k + 1):
                for b in range(min(25, d) + 1):
                    if k < 5 and j + b < 6:
                        totals["fine"] += 15 * 16
                    else:
                        totals["coarse_pairs"] += 1
        yield k, charges, empty


def evaluate(q, source, table, totals=None):
    state = early(q, source)
    g = grouped(q, state)
    panels = price_inputs(q)
    if totals is not None:
        totals["states"] += len(state)
        totals["columns"] += len(g)
        panels = dimensions(q, panels, totals)
    return contract(q, source[3], source[4], table, g, panels)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--load", type=int, choices=range(3, sat.LIMIT + 1))
    parser.add_argument("--counts", action="store_true", help="report table sizes on stderr")
    args = parser.parse_args()
    totals = Counter() if args.counts else None
    table = sat.terminal_inputs()
    source = sat.books()
    total = 0
    digest = sha256()
    for q in ([args.load] if args.load else range(3, sat.LIMIT + 1)):
        z = evaluate(q, source, table, totals)
        cap = sat.up(10**6 * z, X)
        assert (cap - 1) * X < 10**6 * z <= cap * X
        line = f"{q} {cap} {z:#x}"
        print(line, flush=True)
        digest.update((line + "\n").encode("ascii"))
        total += cap
    if not args.load:
        assert digest.hexdigest() == ROW_DIGEST and total == 1016573717
        print("grouped millionths", total, "room under 1136", 1136 * 10**6 - total)
        print("rows sha256", digest.hexdigest())
    if totals is not None:
        for key in sorted(totals):
            print(key, totals[key], file=sys.stderr)


if __name__ == "__main__":
    main()
