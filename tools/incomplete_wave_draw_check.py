"""Evaluate dependent draws without replacement on labeled pools."""
from itertools import combinations
from math import comb


def check():
    count = 0
    for n in range(9):
        pool = set(range(n))
        for top in range(n+1):
            for need in range(n+2):
                raw = sum(1 for m in range(top+1) for x in combinations(pool, m)
                          for _ in combinations(pool.difference(x), max(0, need-m)))
                packed = sum(comb(n, m)*comb(n-m, max(0, need-m)) for m in range(top+1))
                assert raw == packed
                count += 1
    print(count, "draws without replacement")


if __name__ == "__main__":
    check()
