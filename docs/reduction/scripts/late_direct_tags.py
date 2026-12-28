"""Replay a monotone upper bound on the 2,752-byte late pages."""

from fractions import Fraction
from functools import cache
from math import ceil, comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_interleave import blocks, directory, field, policy, rank, replay, restore, rounded

BITS = 12


def limits(n):
    threshold = 6 if n <= 11 else 7 if n <= 16 or n >= 25 else 8
    return threshold, 5 if n == 20 else 7


def lift(n, b, state):
    i, age, k, x, y, z, tag = state
    threshold, last = limits(n)
    if b == 0 or k+x+y+z < threshold:
        return state
    tx, ty, tz = tag % 3, tag//3 % 3, tag//9
    tag = (2 if x else tx) + 3*(2 if y else ty) + 9*(2 if age == 3 and z else tz)
    if age == 2 and b <= last:
        z = n-k-x-y
    return i, age, k, x, y, z, tag


def solve(n, deck):
    unit = 1 << (38*n-151)
    store = policy(BITS)
    records = {}
    counts = [0]*11

    def step(u, b, following):
        def wrap(kind, f):
            rows = records[u, b, kind] = {}

            @cache
            def row(state):
                if not kind:
                    counts[b] += 1
                    assert lift(n, b, state) == state
                v = f(*state)
                assert v % unit == 0
                code, charge = store(b, kind, state, v//unit)
                if code:
                    rows[state] = code
                assert charge*unit >= v
                return charge*unit

            return lambda *s: row(s if kind else lift(n, b, s))

        return tuple(wrap(j, f) for j, f in enumerate(replay.S.advance(n, u, b, deck, following)))

    common = None
    for b in range(10, 1, -1):
        common = step(16, b, common)
    amounts = {}
    for u in (16, 32, 64):
        root = step(u, 0, step(u, 1, common))[0]
        amounts[u] = sum(comb(n, k)*(u-1)**(n-k)*root(0, 3, k, 0, 0, 0, 0)
                         for k in range(n+1))
    return amounts, records, counts


def estimate(stored):
    idx = directory(stored)
    count = digits = slots = 0
    for n, tables in stored.items():
        for (_, b, kind), rows in tables.items():
            count += len(rows)
            if not rows:
                continue
            if kind:
                digits += (2*(n+1)*(BITS+7)+3)//4
                continue
            groups = {}
            for s, code in rows.items():
                j = rank(idx, n, b, s)
                groups.setdefault(s[:3], []).append((j, code))
            for group, entries in groups.items():
                start = min(j for j, _ in entries)
                length = max(j for j, _ in entries)-start+1
                body = [0]*length
                for j, code in entries:
                    assert not body[j-start]
                    body[j-start] = code
                data = blocks(body, BITS+7)
                for j in range(length):
                    code = field(data, BITS+7, j)
                    if code:
                        s = restore(n, field(idx[-1], 28, start+j))
                        assert s[:3] == group and rows[s] == code
                        assert rank(idx, n, b, s) == start+j
                slots += length
                digits += 12 + (length*(BITS+7)+3)//4
    digits += 24 + sum((x.bit_length()+3)//4 for xs in idx[4:] for x in xs)
    print("Keys", idx[0], "stored", count, "fine slots", slots, "estimated hex digits", digits)


def main(deck):
    _, caps, units = replay.costs()
    upper = rounded(deck)
    high = fine = cells = 0
    worst = Fraction(0)
    stored = {}
    for n in range(7, 29):
        amounts, stored[n], counts = solve(n, upper)
        fine += sum(counts)
        ratio = max(Fraction(x, caps[u, n]) for u, x in amounts.items())
        print(n, *limits(n), "margin ppm", (1-ratio)*10**6//1, "fine", sum(counts), flush=True)
        worst = max(worst, ratio)
        high += sum(ceil(units[u, n]*x) for u, x in amounts.items())
        cells += len(amounts)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    print("Fine", fine, "worst ppm", (1-worst)*10**6//1, "high", high,
          "total", total, "spare", 1144*2**20-total)
    estimate(stored)
    assert cells == 66 and worst < 1 and total <= 1144*2**20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
