"""Compare exact assignment sums with stopped moments and old-label reuse."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


def roll(old, slots, p):
    if not old:
        return p**len(slots)
    return roll(old[1:], slots, p) + sum(
        rate(old[0], z)*roll(old[1:], slots-{z}, p) for z in slots)


count = 0
for q in range(1, 6):
    for d in range(q+1):
        old = list(range(d))
        def rate(i, z):
            return F(2+i+z if i < d else 1, 2048)
        moments = [sum(prod(F(i+1, 2048) for i in xs)
                       for xs in permutations(range(q), m)) for m in range(q+1)]
        for r in range(5):
            slots = set(range(r))
            bill = sum(prod(rate(i, z) for z, i in enumerate(xs))
                       for xs in permutations(range(q), r))
            for c in range(min(r, q)+1):
                for p in (F(1, 500), F(1, 25)):
                    ceiling = max(moments[m]/p**(m-c) for m in range(c, q+1))
                    assert p**c*moments[d]*bill <= ceiling*p**d*roll(old, slots, p)
                    count += 1
print(count, "weighted assignment comparisons checked")
