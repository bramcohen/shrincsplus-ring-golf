"""Nested adaptive draws preserve total weight when the downstream record is fixed first."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for a, b, c in product(range(1, 10), repeat=3):
        later = [(j, Fraction(1, a)) for j in range(a)]
        pairs = {}
        for j, w in later:
            number = b if j % 2 else c
            for i in range(number):
                pairs[i, j] = w / number
        assert sum(pairs.values()) == 1
        count += 1
    print(count, "adaptive families checked")


if __name__ == "__main__":
    check()
