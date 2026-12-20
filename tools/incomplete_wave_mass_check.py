"""Compare the two orders of summation over states and late subsets."""
from fractions import Fraction as F
from math import factorial as fac, comb
from itertools import combinations

from incomplete_terminal_round_check import up


def check():
    count = 0
    for h in range(7):
        for j in range(h+1):
            i = h-j
            mass = sum(F(1+k+2*c+3*d, fac(k)) for k in range(i+1)
                       for c in range(j+1) for d in range(j-c+1))
            for r in range(h+1):
                if r == 1:
                    continue
                for a in range(9):
                    unit = up(r, F(1, 2**(max(0, 4-a)*(r-1)))) if r else F(1)
                    lhs = sum(mass*fac(i)*fac(j)*unit**sum(x < r for x in L)
                              for L in combinations(range(h), j))
                    rhs = fac(r)*fac(h-r)*mass*sum(
                        comb(i, r-l)*comb(j, l)*unit**l for l in range(r+1))
                    assert lhs == rhs
                    count += 1
    print(count, "state and late-subset sums")


if __name__ == "__main__":
    check()
