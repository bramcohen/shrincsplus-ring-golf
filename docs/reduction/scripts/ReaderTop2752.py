"""Exact endpoints of the reader top inequality at 2752 bytes."""
from fractions import Fraction


def main():
    f = Fraction(1, 2**128)
    beta = 1 + Fraction(1, 2**80)
    epsilon = Fraction(1, 2**160)
    n = 2**127
    c = 119808
    b = 26 * c
    assert b == 3115008
    delta = Fraction(1, 2**1500) + b * 2**40 * f * epsilon
    assert c * f <= Fraction(1, 2**60)
    assert 6 * n * f == 3
    assert 4 * epsilon + delta / f < Fraction(1, 2**97) < 1 - 1 / beta
    credit = beta * 4 * f * (1 - epsilon)
    debit = f + beta * (delta + 6 * n * f**2)
    assert credit - debit > Fraction(1, 2**209)
    print("Four-read credit exceeds the debit by more than 2^-209")


if __name__ == "__main__":
    main()
