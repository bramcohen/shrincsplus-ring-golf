"""Count actual subsets within an individual width class."""
from fractions import Fraction
from itertools import combinations
from math import factorial as fac


def check():
    total = 0
    for early in [True, False]:
        for m in range(8):
            for a in range(8):
                for b in range(8-a):
                    for l in range(a+b+2):
                        n, fee = 9, Fraction(3, 128)
                        raw = sum(n**(m-l) * fee**l
                                  for _ in combinations(range(a+b), l)
                                  if m == a+b and a == (m if early else 0))
                        expected = 0
                        if m == a+b and a == (m if early else 0) and l <= m:
                            expected = (fac(a)*fac(b)*n**(m-l)*fee**l
                                        / (fac(m-l)*fac(l)))
                        assert raw == expected
                        total += 1
    print(total, "class charges")


if __name__ == "__main__":
    check()
