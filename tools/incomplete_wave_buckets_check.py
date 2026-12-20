"""Group physical label levels into the consecutive width classes."""
from itertools import product


def check():
    count = 0
    for inner in (False, True):
        first = 2+int(inner)
        for last in range(5, 9):
            for levels in product(range(first, 13), repeat=3):
                buckets = [{a for a, v in enumerate(levels) if v == j}
                           for j in range(first, last+1)]
                assert sum(map(len, buckets)) <= len(levels)
                grant = 512//2**last
                charged = sum(len(pool)*(1024//2**j-grant)
                              for j, pool in enumerate(buckets, first))
                assert charged == sum(1024//2**j-grant for j in levels if j <= last)
                count += 1
    print(count, "stock groupings")


if __name__ == "__main__":
    check()
