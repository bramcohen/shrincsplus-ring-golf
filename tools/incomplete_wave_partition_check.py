"""Count assignments to the two repair sets and the next early class."""
from itertools import combinations
from math import factorial as fac


def check():
    count = 0
    for merge in (False, True):
        for fresh in range(6):
            for late in range(7):
                for e in range(fresh + 1):
                    for f in range(late + 1):
                        for x in range(late - f + 1):
                            if not merge and late != f + x:
                                continue
                            c = 0 if merge else 3
                            y = late - f - x + c
                            names = set(range(late))
                            ways = sum(1 for _ in combinations(range(fresh), e)
                                       for repairs in combinations(names, f)
                                       for _ in combinations(names.difference(repairs), x))
                            unit = fac(fresh - e) * fac(e) * fac(f) * fac(x) * fac(y)
                            assert ways * unit == fac(fresh) * fac(late) * fac(c)
                            count += 1
    print(count, "partitions across both block modes")


if __name__ == "__main__":
    check()
