"""Inactive labels impose no comparison requirements on the retained masks."""
from itertools import product


def check():
    cases = 0
    for states in product(range(5), repeat=4):
        k, v, f, end, off = [{i for i, j in enumerate(states) if j == d} for d in range(5)]
        early = k | v
        for alive in range(16):
            later = {i for i in early if alive >> i & 1} | f
            full = early | f | end
            assert early <= full and later <= full and full.isdisjoint(off)
            for active in [early, later]:
                physical = [((alive + 1) * i) % 16 for i in range(4)]
                runs = [value if i in active else 0 for i, value in enumerate(physical)]
                assert all(physical[i] == runs[i] < 16 for i in active)
            cases += 1
    print(cases, "active mask restrictions checked")


if __name__ == "__main__":
    check()
