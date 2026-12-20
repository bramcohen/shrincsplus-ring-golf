"""Weighted covers with held history and selected labels on a small joint law."""
from fractions import Fraction as F
from itertools import product, combinations


def test():
    count = 0
    for n in range(1, 5):
        rows = list(product(range(2), repeat=n))
        for t in range(1, n+1):
            for j in range(1, t+1):
                sets = list(combinations(range(n), j))
                weight = F(1, len(list(combinations(range(t), j))))
                for cutoff in range(n+1):
                    held = [x for x in rows if sum(x) >= cutoff]
                    lhs = sum(sum(a*b for a, b in zip(x, y)) >= t
                              for x, y in product(held, rows))
                    rhs = sum(weight*sum(all(x[i] for i in s) for x in held)
                              *sum(all(y[i] for i in s) for y in rows) for s in sets)
                    assert lhs <= rhs
                    count += 1
    print(count, "weighted covers with held histories")


if __name__ == "__main__":
    test()
