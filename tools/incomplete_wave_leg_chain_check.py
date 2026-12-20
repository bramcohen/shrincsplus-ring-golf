"""Check one and two levels of grouping with shared terminal records."""
from fractions import Fraction
from itertools import product


def check():
    rows = list(product(range(2), repeat=3))
    for mask in range(1 << len(rows)):
        chosen = [(a, b, c) for i, (a, b, c) in enumerate(rows) if (mask >> i) & 1]
        prices = [Fraction(1, 3), Fraction(2, 3)]
        value = sum(prices[a] * prices[b] * prices[c] for a, b, c in chosen)
        grouped = sum(prices[a] * sum(prices[b] * sum(
            prices[c] for i, j, c in chosen if i == a and j == b)
            for b in range(2)) for a in range(2))
        assert value == grouped <= 1
    print("256 linked subfamilies checked")


if __name__ == "__main__":
    check()
