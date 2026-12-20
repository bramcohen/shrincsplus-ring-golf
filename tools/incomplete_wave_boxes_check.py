"""Check factoring a prefix family with several fractional suffix choices."""
from fractions import Fraction as F
from itertools import product
from math import comb


def test():
    count = 0
    for n in range(1, 7):
        rows = list(product(range(2), repeat=n))
        for t in range(1, n+1):
            for j in range(1, t+1):
                for cutoff in range(n+1):
                    x = sum(F(comb(sum(row), j), comb(t, j)) for row in rows)
                    held = sum(sum(row) >= cutoff for row in rows)
                    physical = held*sum(sum(row) >= t for row in rows)
                    assert physical <= held*x
                    count += 1
    print(count, "prefix sums")


if __name__ == "__main__":
    test()
