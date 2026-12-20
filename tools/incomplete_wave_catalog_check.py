"""Deduplicate offers across draws before summing within each owner and late set."""
from fractions import Fraction
from itertools import combinations, product


def check():
    keys = [(frozenset(i for i, t in enumerate(row) if t),
             frozenset(i for i, t in enumerate(row) if t == 2))
            for row in product(range(3), repeat=3) if any(row)]
    offers = [(i, s, late) for i in range(3) for s, late in keys]
    draws = [set(o for o in offers if (o[0] + len(o[1]) + len(o[2])) % 4 != d)
             for d in range(4)]
    available = set().union(*draws)
    for chosen in draws:
        for subset in combinations(list(chosen), 2):
            weight = {o: Fraction(j + 1, 3) for j, o in enumerate(subset)}
            total = sum(sum(weight.get(o, 0) for o in available if o[1:] == key) for key in keys)
            assert total == 1
    print("4 overlapping draws and", len(available), "distinct offers checked")


if __name__ == "__main__":
    check()
