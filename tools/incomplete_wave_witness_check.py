"""Normalize silent owners before computing the two active classes."""
from itertools import product


def check():
    count = 0
    for runs in product(range(6), repeat=5):
        active = {a for a, u in enumerate(runs) if u}
        prior = {a for a, u in enumerate(runs) if u == 1}
        fresh = {a for a, u in enumerate(runs) if u >= 2}
        assert active == prior | fresh and not prior.intersection(fresh)
        assert all(runs[a] == 0 for a in set(range(5))-active)
        count += 1
    print(count, 'normalized choices')


if __name__ == "__main__":
    check()
