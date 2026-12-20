"""Expand a fractional pair into all assignments of later reuse labels."""
from fractions import Fraction
from itertools import combinations


def check():
    count = 0
    for n in range(7):
        for a in range(n+1):
            left, right = set(range(a)), set(range(a, n))
            def f(x):
                return Fraction(2, 5) * 9**(a-len(x)) * Fraction(3, 512)**len(x)
            def g(y):
                return 5**(n-a-len(y)) * Fraction(3, 256)**len(y)
            for l in range(n+1):
                raw = sum(f(left & set(r))*g(right & set(r)) for r in combinations(range(n), l))
                aggregate = sum(sum(f(x) for x in combinations(left, j)) *
                                sum(g(y) for y in combinations(right, l-j)) for j in range(l+1))
                assert raw == aggregate
                count += 1
    print(count, "fractional return expansions")


if __name__ == "__main__":
    check()
