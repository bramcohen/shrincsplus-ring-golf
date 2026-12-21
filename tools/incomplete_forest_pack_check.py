"""Compare packed marker evaluations with explicit coefficients on small forests."""
from fractions import Fraction
from functools import cache

from incomplete_terminal_round_check import up

cases = 0
for length in range(1, 5):
    for h in range(1, 6):
        width = length << h
        arcs = []
        for i in range(h):
            u = 1 << (h-i-1)
            for x in range((length << i) + 1):
                arcs.append((max(0, (2*x-1)*u), min(width, (2*x+1)*u), i))
        for gap in range(min(width, 4)):
            @cache
            def value(c, l, y, need, x):
                if not c:
                    return int(y + gap >= width and not need)
                if y + gap >= width:
                    return 0
                return sum((1 + ((1 << i)-1)*x) *
                           value(c-1, y+gap, b, need and i+1 != h, x)
                           for a, b, i in arcs if l < a <= y+gap and y < b)

            @cache
            def coefficient(c, l, y, need, r):
                if r < 0 or r > c:
                    return 0
                if not c:
                    return int(y + gap >= width and not need)
                if y + gap >= width:
                    return 0
                total = 0
                for a, b, i in arcs:
                    if l < a <= y+gap and y < b:
                        child = (c-1, y+gap, b, need and i+1 != h)
                        total += coefficient(*child, r) + ((1 << i)-1)*coefficient(*child, r-1)
                return total

            for c in range(7):
                state = (c, -1, 0, True)
                base = value(*state, 1) + 1
                total = sum(1 << i for _, _, i in arcs)
                assert base <= total**c + 1
                packed = value(*state, base)
                for r in range(c+2):
                    assert (packed // base**r) % base == coefficient(*state, r)
                    cases += 1
print(cases, "packed marker checks passed")

for e in (4, 6, 7, 8):
    for j in range(10):
        p = up(8, Fraction(((1 << j)-1)**e)) if j else Fraction(0)
        assert (p * 2**64).denominator == 1
print("40 scaled marker prices are integral")
