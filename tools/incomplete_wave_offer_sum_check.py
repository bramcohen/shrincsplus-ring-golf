"""Verify both orders of summation over owners, marks and late sets."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def sets(s):
    return [frozenset(u) for j in range(len(s)+1) for u in combinations(s, j)]


def test():
    for n in range(1, 7):
        all_sets = sets(range(n))

        def cost(u, s, l):
            return (F(len(s)+1, len(l)+1)*F(3, 4)**len(u & l)
                    *prod(F(i+1, n) for i in u))

        direct = sum(cost(u, s, l) for s in all_sets if s for l in sets(s)
                     for u in sets(s) if len(u) != 1)
        by_degree = sum(cost(u, s, l) for u in all_sets if len(u) != 1
                        for s in all_sets if s and u <= s for l in sets(s))
        assert direct == by_degree
    print("all weighted subsets through six owners")


if __name__ == "__main__":
    test()
