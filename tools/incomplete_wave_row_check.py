"""Count the choices of which markers in a fixed class are reused."""
from math import comb, factorial as fac
from fractions import Fraction as F
from itertools import combinations


def test():
    count = 0
    for m in range(29):
        for l in range(m+1):
            for sites, fee in ((1, 4), (3, 12), (5, 24), (9, 48), (17, 96), (33, 192)):
                coefficient = F(sites**(m-l)*fee**l, 2**(11*l)*fac(m-l)*fac(l))
                assert fac(m)*coefficient == comb(m, l)*sites**(m-l)*F(fee, 2048)**l
                if m <= 7:
                    assert fac(m)*coefficient == sum(
                        sites**(m-l)*F(fee, 2048)**l for _ in combinations(range(m), l))
                count += 1
    print(count, "reused-marker coefficients")


if __name__ == "__main__":
    test()
