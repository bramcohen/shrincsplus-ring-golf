"""Check ordinary return choices against the factorial for later names."""
from fractions import Fraction as F
from math import comb, factorial as fac, perm
from itertools import combinations


def test():
    count = 0
    for a in range(8):
        for i in range(a+1):
            for y in range(5):
                for l in range(4):
                    for hi in range(l, 9):
                        for fee in (F(1, 256), F(1, 512)):
                            explicit = sum(
                                fac(y+l+r)*fee**r
                                for r in range(a-i+1) if 2 <= y+l+r <= hi
                                for _ in combinations(range(a-i), r))
                            grouped = fac(y)*sum(
                                comb(a-i, r)*perm(y+l+r, l+r)*fee**r
                                for r in range(min(a-i, hi-l)+1) if 2 <= y+l+r <= hi)
                            assert explicit == grouped
                            count += 1
    print(count, "departed-label sums")


if __name__ == "__main__":
    test()
