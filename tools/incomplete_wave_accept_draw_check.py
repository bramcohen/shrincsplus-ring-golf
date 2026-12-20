"""Check coverage by full branches with a fixed continuation on each draw."""
from itertools import combinations, product


def check():
    count = 0
    for a, b, top, demand in product(range(6), repeat=4):
        if demand > min(a, top)*2+b:
            continue
        first = set(range(a))
        second = set(range(a, a+b))
        mass = sum(1 for m in range(top+1) for x in combinations(first, m)
                   for y in combinations(second.difference(x), max(0, demand-2*m))
                   if len(x)+len(y) == len(set(x).union(y)))
        assert mass >= 1
        count += 1
    print(count, "full-branch covers")


if __name__ == "__main__":
    check()
