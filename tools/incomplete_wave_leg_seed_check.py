"""The unpaid endpoint uses the fresh factorial, excluding incoming centers."""
from fractions import Fraction
from math import factorial


def check():
    count = 0
    for i in range(29):
        for z in range(29 - i):
            entries = [Fraction(1 + i, (r + 1) * (z + 2)) for r in range(z + 1)]
            virt = sum(entries) / factorial(z)
            assert sum(entries[::2]) <= virt * factorial(z) == sum(entries)
            count += 1
    print(count, "endpoint normalization cases checked")


if __name__ == "__main__":
    check()
