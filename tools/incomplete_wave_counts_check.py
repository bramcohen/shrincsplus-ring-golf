"""Check conversion from fixed late names to the two binomial factors."""
from itertools import combinations
from math import comb, factorial as fac


def test():
    count = 0
    for h in range(29):
        for r in range(h+1):
            for size in range(h+1):
                i = h-size
                for j in range(max(0, r-i), min(size, r)+1):
                    ways = comb(r, j)*comb(h-r, size-j)
                    if h <= 9:
                        assert ways == sum(sum(x < r for x in v) == j
                                           for v in combinations(range(h), size))
                    assert ways*fac(i)*fac(size) == fac(r)*fac(h-r)*comb(i, r-j)*comb(size, j)
                    count += 1
    print(count, "late-subset multiplicities")


if __name__ == "__main__":
    test()
