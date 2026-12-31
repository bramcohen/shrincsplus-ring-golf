"""Enumerate compatible low-bill packages in the dense two-pass model."""
from fractions import Fraction as Q
from itertools import product

# Values in micro-G, bytes, microseconds. Charge package overhead once.
table = {
    "F": (Q("-4.579066021"), 4096, 2000000),
    "D": (Q("0.028091"), 20000, -168117936),
    "R": (Q("0.866222806"), 95000, -63243931680 + 783479690),
    "RP": (Q("0.924123373"), 120000, -63243931680 + 340137140),
    "T": (Q(2232948933 - 2239234048, 2**20), 4096, 2000000),
    "S": (0, 0, -13652600),
    "S1": (Q(2240242548 - 2239234048, 2**20), 4096, -15334280 + 2000000),
    "B": (47, -15000, -42534850),
    "E": (0, -808473, 12966200),
    "M": (0, -162088, 0),
}

def options():
    for f, d, rp, j, late in product(
        ("", "F"), ("", "D"), ("", "R", "RP"),
        ("", "T", "S", "S1", "B"), ("", "E", "EM")
    ):
        ids = tuple(filter(None, (f, d, rp, j, *late)))
        g, b, us = (sum((table[k][i] for k in ids), Q()) for i in range(3))
        if g > 0 or b > 0 or us > 0:
            continue
        if not any(table[k][0] > 0 for k in ids):
            continue
        yield (g, int(b), int(us)), ids


def dominates(a, b):
    return a != b and all(x <= y for x, y in zip(a, b))


if __name__ == "__main__":
    results = sorted(options())
    print("balanced", len(results))
    for values, ids in results:
        if not any(dominates(other, values) for other, _ in results):
            print("+".join(ids), *values)
