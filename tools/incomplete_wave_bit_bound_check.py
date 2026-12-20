"""Check the target split and restoration of the rank and weight factors."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for cut, mask, weight, guard, bits in product(
            (28, 32), range(3), range(3), range(5), range(12)):
        target = Fraction(1, 2 ** (46 - cut))
        rank = Fraction(mask, 5)
        repair = Fraction(weight, 3)
        residual = Fraction(guard, 4)
        raw = target * Fraction(1, 2 ** bits) * (rank * residual) * repair
        reduced = Fraction(1, 2 ** (44 - cut)) * rank * repair
        assert raw == reduced * (Fraction(1, 4) * Fraction(1, 2 ** bits) * residual)
        count += 1
    print(count, "unmarked amount reductions checked")


if __name__ == "__main__":
    check()
