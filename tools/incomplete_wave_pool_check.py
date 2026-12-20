"""Sum over all late subsets and compare with wavePart at the actual degree."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial as fac, comb

from incomplete_terminal_round_check import up


def test():
    count = 0
    for h in range(9):
        for r in range(h+1):
            if r == 1:
                continue
            for a in range(9):
                x = up(r, F(1, 2**(max(0, 4-a)*(r-1)))) if r else F(1)
                for j in range(h+1):
                    i = h-j
                    base = 2**(i*a+j*max(0, a-4))
                    lhs = sum(x**sum(y < r for y in L) for L in combinations(range(h), j))
                    rhs = sum(comb(i, r-l)*comb(j, l)*x**l for l in range(r+1))
                    assert base*fac(i)*fac(j)*lhs == fac(r)*fac(h-r)*base*rhs
                    count += 1
    print(count, "pooled wave prices")


if __name__ == "__main__":
    test()
