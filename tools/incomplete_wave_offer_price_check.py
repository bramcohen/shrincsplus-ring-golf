"""Check expanding marks after a fractional choice of owners."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def test():
    count = 0
    for h in range(8):
        for a in range(h+1):
            for m in range(1, 5):
                weight = F(1, m)
                base = prod(F(i+1, 8 if i < a else 16) for i in range(h))
                def factor(u):
                    return prod(F(i+1, m+2) for i in u)*prod(F(m, i+2) for i in u)
                extra = sum(factor(u) for r in range(2, h+1) for u in combinations(range(h), r))
                value = base*(1+extra)*weight
                terms = sum(base*weight*prod(F(i+1, m+2) for i in u)*prod(F(m, i+2) for i in u)
                            for r in range(h+1) if r != 1 for u in combinations(range(h), r))
                assert value == terms
                count += 1
    print(count, "weighted degree expansions")


if __name__ == "__main__":
    test()
