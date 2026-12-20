"""Verify terminal survivor and guard subsets stay inside the charged owners."""
from itertools import product


def check():
    count = 0
    for word in product(range(6), repeat=5):
        k, z, older, x, y, unused = [
            {i for i, s in enumerate(word) if s == j} for j in range(6)]
        terminal = k | z | x | y
        owners = terminal | older
        fresh = y
        for alive in (k, x, k | x, set()):
            assert alive.isdisjoint(fresh) and alive | fresh <= terminal <= owners
            assert unused.isdisjoint(owners)
            count += 1
    print(count, "guard subset checks passed")


if __name__ == "__main__":
    check()
