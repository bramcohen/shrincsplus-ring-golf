"""Normalize the terminal ledger on disjoint centers and fresh labels."""
from fractions import Fraction
from itertools import product
from math import prod


def check():
    count = 0
    for roles in product(range(5), repeat=5):
        centers, arrivals, repairs, later, fresh = [
            {i for i, t in enumerate(roles) if t == j} for j in range(5)]
        z = arrivals | repairs | later | fresh
        assert (centers | z) - (centers | arrivals) - repairs == z - arrivals - repairs
        bit = [Fraction(1, 2 ** (i + 1)) for i in range(5)]
        merged = prod(bit[i] for i in centers | arrivals)
        assert merged == prod(bit[i] for i in centers) * prod(bit[i] for i in arrivals)
        count += 1
    print(count, "ledger conversions checked")


if __name__ == "__main__":
    check()
