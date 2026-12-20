"""Adding a canonical physical shape to each key preserves that draw's weight."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for row in product(range(3), repeat=6):
        keys = [i for i, group in enumerate(row) if group]
        data = {(i, row[i]): Fraction(i + 1, 7) for i in keys}
        assert len(data) == len(keys)
        assert sum(data.values()) == sum(Fraction(i + 1, 7) for i in keys)
        count += 1
    print(count, "shape assignments checked")


if __name__ == "__main__":
    check()
