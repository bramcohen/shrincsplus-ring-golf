"""A nonzero fixed repair contributes to the sparse monomial list."""
from fractions import Fraction
from itertools import product
from math import factorial


def check():
    count = 0
    for a in range(9):
        coeffs = {}
        rows = []
        for j in range(9 - a):
            for l, e, side in product(range(j + 1), range(j + 1), range(3)):
                fee = Fraction((j + l + 2 * e + side) % 4 if (j + e) % 3 else 0, 7)
                key = j, l, e
                rows.append((key, fee))
                coeffs[key] = coeffs.get(key, 0) + fee / (factorial(e) * factorial(j - e))
        sparse = {k: v for k, v in coeffs.items() if v}
        for key, fee in rows:
            j, l, e = key
            if fee:
                assert key in sparse and fee <= sparse[key] * factorial(e) * factorial(j - e)
            count += 1
    print(count, "sparse repair contributions checked")


if __name__ == "__main__":
    check()
