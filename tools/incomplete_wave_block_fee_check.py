"""Recover the fresh count and penalty within each block index."""
from itertools import product


def check():
    cases = 0
    for a, j, z in product(range(29), repeat=3):
        if a + j > 28:
            continue
        lo, hi, pen = next(g for g in [(0, 5, 3), (6, 12, 8), (13, 29, 15)]
                           if g[0] <= z <= g[1])
        assert pen == (3 if lo == 0 else 8 if lo == 6 else 15)
        for k, e in product(range(a + 1), range(j + 1)):
            fresh = set(range(k, a))
            early = set(range(a, a + e))
            labels = fresh | early
            assert len(labels) == a - k + e
            assert labels - early == fresh
            cases += 1
    print(cases, "indexed stage parameters checked")


if __name__ == "__main__":
    check()
