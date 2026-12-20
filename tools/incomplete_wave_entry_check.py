"""Compare the actual initial and late subsets with the slice weight."""
from fractions import Fraction
from itertools import combinations
from math import factorial as fac


def check():
    count = 0
    for early in range(9):
        for late in range(9):
            for k in range(early + 1):
                for y in range(late + 1):
                    raw = sum(fac(early-len(centers)) * fac(late-len(old)) * fac(len(old))
                              for centers in combinations(range(early), k)
                              for old in combinations(range(late), y))
                    assert raw == Fraction(fac(early)*fac(late), fac(k))
                    count += 1
    print(count, "initial center and late subsets")


if __name__ == "__main__":
    check()
