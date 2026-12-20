"""Repeated group and monomial keys can only increase the table charge."""
from itertools import product


def check():
    cases = 0
    for length in range(6):
        for keys in product(range(3), repeat=length):
            for mask in range(64):
                rows = [(k, w) for k, w in product(range(3), (1, 2))
                        if k in keys and (mask >> (2 * k + w - 1)) & 1]
                assert sum(w for k, w in rows) <= sum(3 for k in set(keys)) <= 3 * len(keys)
                cases += 1
    print(cases, "key lists and subfamilies checked")


if __name__ == "__main__":
    check()
