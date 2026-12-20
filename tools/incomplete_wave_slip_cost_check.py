"""Compare the price of each weighted family with labeled row prices."""
from fractions import Fraction
from itertools import combinations
from math import factorial as fac


def check():
    count = 0
    for n in range(7):
        for l in range(n+1):
            for a in range(n+1):
                names = set(range(n))
                early = set(range(a))
                for portion in [Fraction(1), Fraction(2, 5)]:
                    raw = sum(portion * Fraction(1, 512)**len(r) * 5**(n-l)
                              for r in combinations(names, l) if early == names)
                    billed = (portion * fac(a)*fac(n-a) * Fraction(1, 512)**l * 5**(n-l)
                              / (fac(l)*fac(n-l)) if a == n else 0)
                    assert raw == billed
                    count += 1
    print(count, "weighted row prices")


if __name__ == "__main__":
    check()
