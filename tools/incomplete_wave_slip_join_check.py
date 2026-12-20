"""Compare the price of a dependent pair with its subset expansion."""
from itertools import combinations
from math import comb


def subsets(pool):
    for m in range(len(pool)+1):
        for x in combinations(pool, m):
            yield set(x)


def check():
    count = 0
    for n in range(7):
        for a in range(n+1):
            e, f = set(range(a)), set(range(a, n))
            for l in range(n+1):
                direct = sum((len(x)+1)*comb(n, l) for x in subsets(e | f))
                expanded = sum((len(x)+len(y)+1)*comb(len(x)+len(y), r)
                               * comb(n-len(x)-len(y), l-r)
                               for x in subsets(e) for y in subsets(f) for r in range(l+1))
                assert direct == expanded
                count += 1
    print(count, "dependent subset expansions")


if __name__ == "__main__":
    check()
