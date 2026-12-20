"""Check that fixed continuation charges factor through the return sum."""
from fractions import Fraction
from itertools import product
from math import comb, factorial


def check():
    cases = 0
    for ret, x, y, l, d in product((256, 512), range(4), range(5), range(4), range(6)):
        costs = [Fraction(factorial(y + l + k), 1 + x + y + l + k) for k in range(d + 1)]
        repairs = [Fraction(1, j + 1) for j in range(l + 2)]
        lhs = sum(c * Fraction(comb(d, k), ret ** k) * (factorial(x) * m)
                  for c in repairs for k, m in enumerate(costs))
        rhs = sum(repairs) * factorial(x) * sum(
            comb(d, k) * m / ret ** k for k, m in enumerate(costs))
        assert lhs == rhs
        cases += 1
    print(cases, "stage fees checked")


if __name__ == "__main__":
    check()
