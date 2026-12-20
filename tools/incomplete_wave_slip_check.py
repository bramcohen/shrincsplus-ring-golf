"""Preserve branch multiplicities for choices with equal label sets."""
from fractions import Fraction
from itertools import combinations


def check():
    count = 0
    for n in range(7):
        available = set(range(n))
        for top in range(n+1):
            slips = []
            for m in range(top+1):
                for x in combinations(available, m):
                    for y in combinations(available.difference(x), 1):
                        for tag, weight in enumerate([Fraction(1, 4), Fraction(3, 4)]):
                            slips.append(((tag, x, y), weight))
            assert len(dict(slips)) == len(slips)
            assert all(set(x).isdisjoint(y) for (_, x, y), _ in slips)
            assert sum(w for _, w in slips) == len(slips)//2
            count += len(slips)
    print(count, "distinct weighted assignments")


if __name__ == "__main__":
    check()
