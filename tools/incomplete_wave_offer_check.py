"""Check weighted rank splitting before choosing the final set of owners."""
from fractions import Fraction as F
from itertools import product


def test():
    count = 0
    for h in range(1, 6):
        draws = list(product(range(2), repeat=h))
        for demand in range(1, h+1):
            event = sum(sum(x*y for x, y in zip(u, v)) >= demand
                        for u, v in product(draws, repeat=2))
            direct = sum(F(sum(x*y for x, y in zip(u, v)), demand)
                         for u, v in product(draws, repeat=2))
            split = sum(F(sum(u[i] for u in draws)*sum(v[i] for v in draws), demand)
                        for i in range(h))
            assert event <= direct == split
            count += 1
    print(count, "fractional rank splits")


if __name__ == "__main__":
    test()
