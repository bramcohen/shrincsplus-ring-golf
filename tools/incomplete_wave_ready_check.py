"""Check the fractional count using distinct singleton witnesses per class."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for stock in product(range(4), repeat=4):
        for need in (1, 3, 7, 16):
            labels = set(range(sum(stock)))
            start = 0
            raw = 0
            for j, a in enumerate(stock):
                valid = set(range(start, start+a))
                raw += sum(Fraction(min(need, 8 >> j), need)
                           for name in labels if name in valid)
                start += a
            expected = sum(n*Fraction(min(need, 8 >> j), need) for j, n in enumerate(stock))
            assert raw == expected
            count += 1
    print(count, "fractional draws")


if __name__ == "__main__":
    check()
