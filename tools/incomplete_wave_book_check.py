"""Check a cover that changes owner sets across fractional choices."""
from fractions import Fraction as F
from itertools import combinations, product


def test():
    count = 0
    for n in range(1, 7):
        for t in range(1, n+1):
            rows = list(product((0, 1), repeat=n))
            for j in range(1, t+1):
                offers = list(combinations(range(n), j))
                den = len(list(combinations(range(t), j)))
                for row in rows:
                    prob = sum(F(all(row[x] for x in s), den) for s in offers)
                    assert int(sum(row) >= t) <= prob
                    count += 1
    print(count, "varying owner covers")


if __name__ == "__main__":
    test()
