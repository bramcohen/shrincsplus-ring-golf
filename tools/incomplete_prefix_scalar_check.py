"""Check the independent old-label product bound on distinct-slot reuse."""
from fractions import Fraction as F
from math import prod


def rate(i, z):
    return F(i*z+1, 128)


def roll(old, slots, p):
    if not old:
        return p**len(slots)
    return roll(old[1:], slots, p) + sum(
        rate(old[0], z)*roll(old[1:], slots-{z}, p) for z in slots)


count = 0
for d in range(6):
    for r in range(6):
        old = list(range(d))
        slots = set(range(r))
        for p in (F(0), F(1, 1000), F(1, 25)):
            price = prod(p+sum(rate(i, z) for z in slots) for i in old)
            assert p**d*roll(old, slots, p) <= p**r*price
            count += 1
print(count, "old-label product bounds checked")
