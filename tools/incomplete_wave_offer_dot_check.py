"""Check extracting the degree and lag part of a weighted suffix bill."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def test():
    count = 0
    for n in range(1, 9):
        for lag in range(9):
            def rate(r):
                return F(0) if r == 1 else F(1, r+2)*F(1, 2**(lag*max(0, r-1)))

            def marks(u):
                return prod(F(i+1, n+1) for i in u)

            terms = [u for r in range(n+1) for u in combinations(range(n), r)]
            direct = sum(rate(len(u))*marks(u) for u in terms if len(u) != 1)
            grouped = sum(rate(r)*sum(marks(u) for u in terms if len(u) == r)
                          for r in range(n+1))
            assert direct == grouped
            count += 1
    print(count, "degree sums")


if __name__ == "__main__":
    test()
