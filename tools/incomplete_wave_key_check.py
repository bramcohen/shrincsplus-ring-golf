"""Test weighted subfamilies with missing keys and repeated records."""
from fractions import Fraction
from itertools import product


def check():
    keys = range(4)
    ticks = [(i, k, Fraction(i + k + 1, 9)) for i, k in product(range(2), keys)]
    for mask in range(1 << len(ticks)):
        rows = [r for j, r in enumerate(ticks) if mask >> j & 1]
        total = sum(w for _, _, w in rows)
        parts = [sum(w for _, j, w in rows if j == k) for k in keys]
        assert sum(parts) == total <= sum(Fraction(2 * k + 3, 9) for k in keys)
    print("256 subfamilies checked")


if __name__ == "__main__":
    check()
