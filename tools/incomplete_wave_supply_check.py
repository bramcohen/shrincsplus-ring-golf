"""Verify that every legal subset choice leaves the later pools intact."""
from itertools import product


def check():
    count = 0
    for v in product(range(2, 6), repeat=4):
        for picks in product((False, True), repeat=4):
            used = set()
            for d in range(2, 6):
                pool = {a for a, j in enumerate(v) if j == d}
                assert not used.intersection(pool)
                used.update(a for a in pool if picks[a])
            assert used == {a for a in range(4) if picks[a]}
            count += 1
    print(count, "pool continuations")


if __name__ == "__main__":
    check()
