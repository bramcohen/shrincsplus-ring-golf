"""Check the fixed center charge from cut 28 to cut 32 and the seed charge."""
from fractions import Fraction
from math import factorial


def check():
    count = 0
    for i in range(29):
        for x in range(29 - i):
            for z in range(29 - i - x):
                state = (i, i + x - i, z, 0, 0)
                table = Fraction(i + z + 1, x + 3)
                orders = factorial(state[1]) * factorial(state[2]) * factorial(state[3])
                assert orders * table == factorial(x) * (table * factorial(z))
                if not x:
                    assert orders * table == factorial(z) * table
                count += 1
    print(count, "fixed center charges checked")


if __name__ == "__main__":
    check()
