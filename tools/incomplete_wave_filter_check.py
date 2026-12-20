"""Price zero at a forbidden activation removes exactly the affected histories."""
from itertools import product
from math import prod


def test():
    count = 0
    for mask in range(16):
        for n in range(6):
            for slots in product(range(4), repeat=n):
                good = all(not ((2*(mask % 8)) & (1 << i)) for i in slots)
                price = prod(0 if i and mask & (1 << (i-1)) else 1 for i in slots)
                assert price == int(good)
                assert 1-price == int(not good)
                count += 1
    print(count, "filtered slot histories")


if __name__ == "__main__":
    test()
