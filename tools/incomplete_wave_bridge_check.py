"""Averaging the fixed-guard inequality preserves the helper bit bound."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for digits in product(range(4), repeat=5):
        costs = [Fraction(1, 2 ** i) for i in range(5)]
        lhs = sum(c * d / (4 * 3) for c, d in zip(costs, digits))
        rhs = sum(sum(c / 4 for c, d in zip(costs, digits) if z < d) for z in range(3)) / 3
        assert lhs == rhs
        count += 1
    print(count, "guard averages checked")


if __name__ == "__main__":
    check()
