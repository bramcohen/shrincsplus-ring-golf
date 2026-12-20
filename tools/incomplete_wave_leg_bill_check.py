"""Verify that fixed entry labels and return subsets determine the transfer."""
from itertools import product


def check():
    keys = {}
    for states in product(range(11), repeat=4):
        parts = [{i for i, s in enumerate(states) if s == j} for j in range(11)]
        _, k, v, e, f, x, y, rk, rv, re, rf = parts
        centers, fresh, early, late = k | rk, v | rv, e | re, f | rf
        ordinary, repair = rk | rv, re | rf
        z = y | ordinary | repair
        labels = late | x | y
        key = tuple(map(frozenset, [centers, fresh, early, late, x, labels, ordinary, repair]))
        assert keys.setdefault(key, z) == z == (labels - late - x) | ordinary | repair
    print(len(keys), "transfer keys checked")


if __name__ == "__main__":
    check()
