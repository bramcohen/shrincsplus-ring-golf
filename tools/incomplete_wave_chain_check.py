"""Check the two early-block transitions against a synthetic positive kernel."""
from math import comb, factorial as fac
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def run(depth, k, a, u, c, d, slim):
    if not depth:
        return F(k+u+1) if a == c == d == 0 else F(0)
    value = F(0)
    for i in range(k+a+1):
        for y in range(u+c+d+1):
            for L in range(min(k+a-i, 5-i-y)+1):
                for j in ([L] if slim else range(L+1)):
                    for t in range(L-j+1):
                        value += (fac(L)*comb(y+j, j)*run(depth-1, i, 0, y+j, t, L-j-t, slim)
                                  / (256 if depth == 1 else 512)**L)
    return value


def test():
    count = 0
    for depth in (1, 2):
        for i in range(6):
            for j in range(6-i):
                for k in range(i+1):
                    for y in range(j+1):
                        args = (depth, k, i-k, j-y, y, 0)
                        assert run(*args, True) <= run(*args, False)
                        count += 1
    print(count, "one- and two-step synthetic comparisons")


if __name__ == "__main__":
    test()
