"""A labeled history pays its whole fee in exactly one of the two classes."""
from itertools import product, permutations
from fractions import Fraction as F


def test():
    count = 0
    for n in range(5):
        for runs in product(range(4), repeat=n):
            for mask in range(8):
                clean = not any(j > 0 and mask & (1 << (j-1)) for j in runs)
                for order in permutations(range(n)):
                    x, y = F(1), F(1)
                    for i in order:
                        x *= F(runs[i]+1, 16)
                        y *= F(runs[i]+1, 16)*int(not ((mask << 1) & (1 << runs[i])))
                    assert (y if clean else x-y) == x
                    count += 1
    print(count, "ordered class assignments")


if __name__ == "__main__":
    test()
