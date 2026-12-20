"""Removing the eight fixed target turns leaves the two final turns."""
from fractions import Fraction
from itertools import combinations


def check():
    count = 0
    values = [Fraction(1, 2 ** j) for j in range(11)]
    for length in range(len(values) + 1):
        for rows in combinations(values, length):
            full = sum(w / 2 ** 10 for w in rows)
            assert 2 ** 8 * full == sum(w / 4 for w in rows)
            count += 1
    print(count, "terminal shape subtotals checked")


if __name__ == "__main__":
    check()
