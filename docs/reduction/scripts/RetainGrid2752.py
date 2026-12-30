"""Replay the final contraction exactly on the emitted upper operands."""
from fractions import Fraction
from functools import cache
from math import ceil, comb, perm
import sys


WIDTH = 512
X = 1 << WIDTH


def pack(row):
    return sum(z << (WIDTH * i) for i, z in enumerate(row))


def rear(v, h):
    return 16 + h if v == 4 else 28 + h if v == 8 else v


def replay(q, lines):
    mask = X**(q + 1) - 1

    def read(tag, key, size, width):
        fields = next(lines).split()
        assert fields[0] == tag and tuple(map(int, fields[1:1+len(key)])) == key
        row = list(map(int, fields[1+len(key):]))
        assert len(row) == size and min(row) >= 0 and max(row).bit_length() <= width
        return row

    def powers(base):
        return [base**i for i in range(q + 1)]

    low, med, hot = map(powers, (8 + X, 8 + 4*X, 8 + 8*X))
    starts = [pack(reversed(read("T", (c,), q-c+1, 75))) << (WIDTH*c)
              for c in range(min(q, 6) + 1)]
    right = {}
    for h in range(q + 1):
        basis = [(start * hot[h-c] << (3*c)) & mask for c, start in enumerate(starts) if c <= h]
        for b in range(min(25, h) + 1):
            rows = []
            for v in range(16):
                row = read("D", (h, b, v), len(basis), 33)
                rows.append(sum(x*y for x, y in zip(row, basis)) & mask)
            right[h, b] = rows + [sum(rows) & mask]

    left_basis = [[low[length-l]*med[l] for l in range(length+1)] for length in range(q+1)]
    fee_basis = [[(perm(a, s) << (2*(a-s))) * med[a-s] for s in range(a+1)]
                 for a in range(q+1)]
    result = 0
    unit = 512
    for k in range(q+1):
        fees = {}
        masks = range(16) if k < 5 else range(1)
        for m in masks:
            for v in range(16 if m else 1):
                for live in range(min(q, 5)+1 if v in (4, 8) else 1):
                    key = rear(v, live)
                    for s in range(k+1):
                        for p in range(q-k+1):
                            fees[m,key,s,p] = pack(read("F", (k,m,key,s,p), s+p+1, 94))

        for j in range(k+1):
            a = k-j

            @cache
            def fee(m, key, p):
                return sum(z * fees[m,key,s,p] for s, z in enumerate(fee_basis[a]))

            left = {}
            for m in masks:
                for d in range(q-k+1):
                    basis = left_basis[q-k-d]
                    row = read("U", (k,j,m,d), len(basis), 111)
                    left[m,d] = sum(z*u for z, u in zip(row, basis))
            for d in range(q-k+1):
                for b in range(min(d, 25)+1):
                    h, p = j+b, d-b
                    lanes = right[h,b]
                    if k >= 5 or h >= 6:
                        z = left[0,d] * ((lanes[16] * fee(0,0,p)) & mask)
                    else:
                        z = 0
                        for m in range(1,16):
                            if left[m,d]:
                                r = sum(lanes[v] * fee(m,rear(v,h),p)
                                        for v in range(16) if lanes[v])
                                z += left[m,d] * (r & mask)
                    # The digit bound includes summation over both masks.
                    value = (z >> (WIDTH*q)) & (X-1)
                    shift = 202 + 8*b + 2*a + 3*q - p
                    assert 0 <= shift <= unit
                    result += (comb(d,b) * value) << (unit-shift)
            fee.cache_clear()
    return Fraction(result, 1 << unit)


def main(lines):
    total = 0
    for q in range(3, 29):
        price = replay(q, lines)
        n, _, _, bound = next(lines).split()
        assert int(n) == q and 0 < price <= Fraction(float.fromhex(bound))
        value = ceil(price * 10**6)
        print(q, value, flush=True)
        total += value
    assert next(lines, None) is None
    print("millionths", total)
    assert 1000 * total + 103713903664 <= 1134 * 10**9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    main(iter(sys.stdin))
