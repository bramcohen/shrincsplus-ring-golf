"""Compare grouped wave entries with concrete choices of marked positions."""
from itertools import combinations
from math import comb
from fractions import Fraction as F

from incomplete_terminal_round_check import up


def test():
    count = 0
    for a in range(9):
        for h in range(9):
            for i in range(h + 1):
                j = h - i
                for r in range(h + 1):
                    if r == 1:
                        continue
                    for e in [0, 4, 6, 7, 8]:
                        def price(l):
                            d = max(0, 4 - a)
                            if e:
                                return up(8, F(1, 2**(d*l*e)))
                            return up(r, F(1, 2**(d*(r-1))))**l if r else F(1)

                        z = sum(price(sum(x >= i for x in u))
                                for u in combinations(range(h), r))
                        p = sum(comb(i, r-l)*comb(j, l)*price(l) for l in range(r+1))
                        assert z == p
                        count += 1
    print(count, "marked-position expansions")


if __name__ == "__main__":
    test()
