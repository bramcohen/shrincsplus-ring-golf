"""Compare individual fixed-return charges to the aggregated test fee."""
from fractions import Fraction
from itertools import combinations
from math import comb


def check():
    count = 0
    for size in range(7):
        for l in range(size+2):
            for central in (False, True):
                for m in range(7):
                    fee = Fraction(1, 512)**l * 3**max(0, size-l)
                    if (size != 1 if central else size != m):
                        fee = 0
                    actual = sum(fee for _ in combinations(range(size), l))
                    assert actual == comb(size, l)*fee
                    count += 1
    print(count, "fixed return fees")


if __name__ == "__main__":
    check()
