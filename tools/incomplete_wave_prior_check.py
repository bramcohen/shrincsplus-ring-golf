"""Check the excluded-label count as earlier slots select subsets."""
from itertools import product


def check():
    count = 0
    for tags in product(range(6), repeat=5):
        active = {a for a, k in enumerate(tags) if k == 0}
        for i in range(4):
            selected = {a for a, k in enumerate(tags) if 1 <= k <= i}
            pool = set(range(5))-active-selected
            assert 5-len(pool) == len(active)+len(selected)
            assert all(tags[a] == 0 or tags[a]-1 < i for a in set(range(5))-pool)
            count += 1
    print(count, "prior owner sets")


if __name__ == "__main__":
    check()
