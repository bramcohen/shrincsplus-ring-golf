"""Retaining ordinary centers preserves the fresh set and all prior survivors."""
from itertools import product


def check():
    count = 0
    for states in product(range(6), repeat=5):
        groups = [{i for i, s in enumerate(states) if s == j} for j in range(6)]
        _, prior, survivor, fresh, center, live_center = groups
        base = prior | survivor | fresh
        full = base | center | live_center
        live = survivor | live_center
        assert full & fresh == base & fresh
        assert base & live <= full & live
        count += 1
    print(count, "terminal guard extensions checked")


if __name__ == "__main__":
    check()
