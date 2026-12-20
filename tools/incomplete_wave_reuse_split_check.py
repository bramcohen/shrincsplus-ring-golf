"""Split every fixed return subset across two disjoint repair assignments."""
from itertools import combinations


def check():
    count = 0
    for n in range(9):
        for a in range(n+1):
            x, y = set(range(a)), set(range(a, n))
            for l in range(n+1):
                direct = {(len(x & set(r)), tuple(sorted(x & set(r))), tuple(sorted(y & set(r))))
                          for r in combinations(range(n), l)}
                expanded = {(j, u, v) for j in range(l+1)
                            for u in combinations(sorted(x), j)
                            for v in combinations(sorted(y), l-j)}
                assert direct == expanded
                count += len(direct)
    print(count, "disjoint return subsets")


if __name__ == "__main__":
    check()
