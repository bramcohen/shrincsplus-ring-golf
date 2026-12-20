"""Compare per-rank and per-helper prices using the same latest spots."""
from fractions import Fraction as F
from itertools import product
from math import prod


def cost(z):
    return F(1+z[0]+z[1], 256)


def reuse(ys, c, d, e, r):
    if not ys:
        return F(d+r == e+c)
    same = reuse(ys[1:], c, d, e, r)
    return same if not r else same+cost(ys[0])*reuse(ys[1:], c, d, e, r-1)


count = 0
p = F(1, 25)
for n in range(6):
    for keys in product(range(3), repeat=n):
        names = list(dict.fromkeys(keys))
        d = len(names)
        route = [(j%3, (j%3+i)%2) for j,i in enumerate(keys)]
        tagged = list(zip(route, map(names.index, keys)))
        spots = [max(z for z,k in tagged if k == r) for r in range(d)]
        direct = [max(z for z,k in zip(route,keys) if k == i) for i in names]
        assert prod(p+cost(z) for z in spots) == prod(p+cost(z) for z in direct)
        for e in range(4):
            assert reuse(spots, 2, d, e, 2) == reuse(direct, 2, d, e, 2)
            count += 1
print(count, "outline price comparisons checked")
