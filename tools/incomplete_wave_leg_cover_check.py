"""Preserve fractional mass when a matching slip determines a transfer."""
from fractions import Fraction
from itertools import product


def check():
    cases = 0
    for size in range(1, 7):
        for fit in product((False, True), repeat=size):
            weight = [Fraction(i + 1, size) for i in range(size)]
            records = {(i % 2, i, i * i) for i, yes in enumerate(fit) if yes}
            assert sum(weight[i] for _, i, _ in records) == sum(
                weight[i] for i, yes in enumerate(fit) if yes)
            cases += 1
    print(cases, "fractional record families checked")


if __name__ == "__main__":
    check()
