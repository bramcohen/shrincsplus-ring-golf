"""Check repeated-helper expansion with a separate fresh column ceiling."""
from itertools import permutations
from fractions import Fraction as F
from math import prod


def rate(y, z):
    return F(1+y+z, 13)


def bill(helpers, s):
    return sum(prod(rate(i, z) for i, z in zip(a, s)) for a in permutations(helpers, len(s)))


def roll(ys, s, price):
    if not ys:
        return price**len(s)
    return roll(ys[1:], s, price)+sum(
        rate(ys[0], z)*roll(ys[1:], s-{z}, price) for z in s)


count = 0
for q in range(6):
    for m in range(q+1):
        fresh = range(m, q)
        old = list(range(m))
        for n in range(5):
            s = set(range(n))
            price = sum(rate(y, n) for y in fresh)
            assert bill(range(q), s) <= roll(old, s, price)
            count += 1
print(count, "old-helper expansions checked")
