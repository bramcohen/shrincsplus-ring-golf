"""Corner cases for four independent finite rank columns and a residual guard."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for pattern in product((None, 0, 1), repeat=4):
        def mass(j, v):
            return Fraction(j + 1 if v else 5 - j, 6)

        left = sum(mass(0, a) * mass(1, b) * mass(2, c) * mass(3, d) * Fraction(z, 2)
                   for a, b, c, d, z in product(range(2), repeat=5)
                   if all(p is None or p == v for p, v in zip(pattern, (a, b, c, d))))
        right = Fraction(1, 2)
        for j, p in enumerate(pattern):
            if p is not None:
                right *= mass(j, p)
        assert right == left
        count += 1
    print(count, "mask and guard products checked")


if __name__ == "__main__":
    check()
