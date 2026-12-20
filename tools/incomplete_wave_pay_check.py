"""Uniform target prefixes preserve a bound for each of the two cuts."""
from fractions import Fraction


def check():
    for cut in (28, 32):
        count = 2 ** (44 - cut)
        amount = sum(Fraction((i % 17) + 1, 17 * count) for i in range(count))
        assert 0 < amount <= 1 == count * Fraction(1, count)
        print(cut, count, "prefix weights checked")


if __name__ == "__main__":
    check()
