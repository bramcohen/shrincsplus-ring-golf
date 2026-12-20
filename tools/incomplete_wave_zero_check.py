"""The zero-degree coefficient never uses a marked price."""
from fractions import Fraction as F
from math import comb


def coeff(n, r, x):
    return comb(n, r)*x**r


def product(n, m, r, x, y):
    return sum(coeff(n, i, x)*coeff(m, r-i, y) for i in range(r+1))


def test():
    count = 0
    for h in range(29):
        for n in range(h+1):
            for x in (F(0), F(1), F(3, 7), F(11, 3)):
                for y in (F(0), F(1), F(2, 11)):
                    assert product(n, h-n, 0, x, y) == 1
                    count += 1
    print(count, "unmarked products")


if __name__ == "__main__":
    test()
