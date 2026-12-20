"""Factor fractional repair weights and rank costs out of linked record prices."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for mask in product((Fraction(0), Fraction(1, 3)), repeat=4):
        for a, b, w, t in product((Fraction(0), Fraction(1, 2), Fraction(1)), repeat=4):
            last = mask[2] * a * (mask[3] * b * 3)
            second = mask[1] * a * (w * 7) * last
            first = mask[0] * b * (t * 5) * second
            assert second == mask[1] * mask[2] * mask[3] * w * (a * 7 * a * b * 3)
            assert first == mask[0] * mask[1] * mask[2] * mask[3] * t * w * (b * 5 * a * 7 * a * b * 3)
            count += 1
    print(count, "rank and repair factors checked")


if __name__ == "__main__":
    check()
