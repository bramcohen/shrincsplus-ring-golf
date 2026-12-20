"""Check the generation-zero choice and its optional inner test."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for i, good, outer, inner, late in product(range(1, 5), *([range(2)]*4)):
        for outer_fee in [Fraction(1, 512), Fraction(1, 256)]:
            base = outer_fee if late else 1
            early = Fraction(3, 512) if late else Fraction(3, 2)
            terms = [1] if not outer else [Fraction(1, 7), base]
            if outer and good and i < 4 and inner:
                terms.pop()
                terms.extend([base*Fraction(1, 9), base*early])
            factor = Fraction(1, 9)+early if good and i < 4 and inner else 1
            assert sum(terms) == (Fraction(1, 7)+base*factor if outer else 1)
            count += 1
    print(count, "slot branches")


if __name__ == "__main__":
    check()
