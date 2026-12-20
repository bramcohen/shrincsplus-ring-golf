"""Compare named return subsets with the compressed return count."""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial as fac


def check():
    checks = 0
    for fee in (Fraction(1, 256), Fraction(1, 512)):
        for a in range(7):
            for i in range(a + 1):
                for l in range(4):
                    for y in range(5):
                        for lo, hi in [(0, 5), (6, 12), (13, 29)]:
                            def mass(r):
                                z = y + l + r
                                return fac(z) * Fraction(1 + i, 1 + z) if lo <= z <= hi else 0
                            raw = sum(mass(len(s)) * fee ** len(s)
                                      for r in range(a - i + 1)
                                      for s in combinations(range(a - i), r))
                            packed = sum(comb(a-i, r) * mass(r) * fee ** r / fac(y)
                                         for r in range(min(a-i, hi-l) + 1))
                            assert raw == fac(y) * packed
                            checks += 1
    print(checks, 'named return comparisons')


if __name__ == '__main__':
    check()
