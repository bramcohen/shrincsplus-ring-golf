"""Count the incoming and oldest subsets for both starting blocks."""
from fractions import Fraction
from itertools import product
from math import factorial, comb


def check():
    count = 0
    for i, j in product(range(29), repeat=2):
        if i + j > 28:
            continue
        for k, c in product(range(i + 1), range(j + 1)):
            orders = factorial(i - k) * factorial(j - c) * factorial(c)
            assert comb(i, k) * comb(j, c) * orders == Fraction(
                factorial(i) * factorial(j), factorial(k))
            count += 1
    print(count, "entry charges checked")


if __name__ == "__main__":
    check()
