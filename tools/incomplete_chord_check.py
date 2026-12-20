"""Check suffix interpolation on sums of two nonnegative monomials."""
from itertools import product


def check():
    count = 0
    for r in range(2, 29):
        lo, hi = (4, 6) if r < 4 else (6, 7) if r < 8 else (7, 8)
        d = r * (hi - lo)
        n = 8 * (r - 1) - r * lo
        assert 0 <= n < d
        for a, b, x, y in product(range(4), repeat=4):
            def price(e):
                return a * x**e + b * y**e

            assert price(8*(r-1))**d <= price(r*lo)**(d-n) * price(r*hi)**n
            count += 1
    print(count, "suffix chord checks")


if __name__ == "__main__":
    check()
