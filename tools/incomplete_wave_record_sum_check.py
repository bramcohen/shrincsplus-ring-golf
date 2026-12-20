"""Enumerate record prices over repair and ordinary return sets."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial


def check():
    for count, l, x in product(range(5), range(4), range(3)):
        returns = [u for k in range(count + 1) for u in combinations(range(count), k)]
        repairs = [(z, r) for z in range(3) for r in combinations(range(3), l)]

        def fixed(z, r):
            return Fraction(z + 1, 2 + sum(r))

        def mass(u):
            return Fraction(factorial(x), 1 + l + len(u)) / 256 ** len(u)

        bound = sum(fixed(z, r) for z, r in repairs) * sum(map(mass, returns))
        rows = [fixed(z, r) * mass(u) * Fraction(j, 3)
                for (z, r), u, j in product(repairs, returns, (1, 2))]
        assert sum(rows) == bound >= sum(rows[::3])
    print("60 record sums checked")


if __name__ == "__main__":
    check()
