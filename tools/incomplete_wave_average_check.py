"""Average a fractional cover over all four small columns and a guard draw."""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def test():
    law = Counter()
    for x, y in product(product(range(2), repeat=5), repeat=2):
        law[tuple(a > b for a, b in zip(x[:4], y[:4])), x[4], y[4]] += 1
    for size in range(1, 9):
        def mass(m, a, b, e, j):
            eligible = [k for k in range(size) if (e+a+k) % 2 == b or k == 0]
            return F(int(j in eligible and m[e % 4]), len(eligible))

        for e in range(size):
            avg = [sum(w*mass(*row, e, j) for row, w in law.items())/1024 for j in range(size)]
            assert sum(avg) == F(1, 4)
    print("36 fractional averages over 1024 rank draws")


if __name__ == "__main__":
    test()
