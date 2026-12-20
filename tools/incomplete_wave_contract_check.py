"""Specialize the contraction to states with only two active age classes."""
from math import comb, factorial as fac
from itertools import permutations


def test():
    count = 0
    for older in range(29):
        for reuse in range(older+1):
            y = older-reuse
            coeff = 0
            for j in range(reuse+1):
                for c in range(reuse-j+1):
                    d = reuse-j-c
                    if c == d == 0:
                        coeff += fac(reuse)*comb(y+j, j)
            assert coeff*fac(y) == fac(older)
            if older < 9:
                assert coeff == sum(1 for _ in permutations(range(older), reuse))
            for dep in range(29-older):
                for r in range(min(reuse, dep)+1):
                    assert coeff*comb(dep, r)*fac(r)*fac(dep-r)*fac(y) == fac(dep)*fac(older)
                    count += 1
    print(count, "return contractions")


if __name__ == "__main__":
    test()
