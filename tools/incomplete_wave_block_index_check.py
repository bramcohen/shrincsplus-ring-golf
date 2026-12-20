"""Enumerate block names and check the prices after grouping subfamilies."""
from itertools import combinations, product
from math import comb


def check():
    cases = 0
    for s, u in product(range(5), repeat=2):
        for e, f, x in product(range(s + 1), range(u + 1), range(u + 1)):
            for a in range(4):
                rows = [(E, F, X, i)
                        for E in combinations(range(s), e)
                        for F in combinations(range(u), f)
                        for X in combinations(set(range(u)).difference(F), x)
                        for i in range(a + 1)]
                assert len(rows) == len(set(rows))
                count = comb(s, e) * comb(u, f) * comb(u - f, x)
                assert sum(i + 1 for E, F, X, i in rows) == count * comb(a + 2, 2)
                cases += 1
    print(cases, "block name enumerations checked")


if __name__ == "__main__":
    check()
