"""Subtract filtered mass only after pairing the same history on both sides."""
from fractions import Fraction as F
from itertools import product
from math import factorial


def test():
    count = 0
    for n in range(5):
        for avoid in range(8):
            total, good, bad = F(0), F(0), F(0)
            for x in product(range(4), repeat=n):
                w = F(1+sum(x), 11*factorial(n))
                y = w if all(not ((2*avoid) & (1 << j)) for j in x) else F(0)
                total += w
                good += y
                bad += w-y
                assert w-y >= 0
                count += 1
            assert total-good == bad
    print(count, "paired mass differences")


if __name__ == "__main__":
    test()
