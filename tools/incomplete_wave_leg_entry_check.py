"""Compare the transition target with the entry state in both merge modes."""
from itertools import combinations


def check():
    count = 0
    for ends in combinations(range(34), 6):
        k, v, e, f, x, y = [b - a - 1 for a, b in zip((-1,) + ends, ends)]
        a, j = k + v, e + f
        early, late = a + e, f + x + y
        for merge in (False, True):
            oldest = 0 if merge else y
            target = k, a - k + e, j - e + x + (y if merge else 0), oldest, 0
            assert target == (k, early - k, late - oldest, oldest, 0)
            count += 1
    print(count, "entry states checked")


if __name__ == "__main__":
    check()
