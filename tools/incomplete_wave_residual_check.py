"""Split helper refinements according to a selected terminal shape per digit."""
from fractions import Fraction
from itertools import product


def check():
    count = 0
    for assignments in product(range(4), repeat=5):
        mass = [Fraction(i + 1, 16) for i in range(5)]
        groups = {w: [i for i, j in enumerate(assignments) if j == w]
                  for w in set(assignments) if w}
        subtotal = sum(sum(mass[i] for i in rows) / 4 for rows in groups.values())
        assert subtotal == sum(mass[i] / 4 for i, w in enumerate(assignments) if w)
        count += 1
    print(count, "terminal refinement assignments checked")


if __name__ == "__main__":
    check()
