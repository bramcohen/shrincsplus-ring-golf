"""Keep only fitting branches with a valid chosen-set continuation."""
from fractions import Fraction
from itertools import combinations


def check():
    count = 0
    for n in range(1, 8):
        available = range(n)
        for mask in range(1, 2**n):
            valid = {i for i in available if mask >> i & 1}
            for m in range(1, len(valid)+1):
                fits = [set(s) for s in combinations(available, m) if set(s) <= valid]
                weight = Fraction(1, len(fits))
                assert sum(weight for s in fits if s <= valid) >= 1
                count += 1
    print(count, "covered valid selections")


if __name__ == "__main__":
    check()
