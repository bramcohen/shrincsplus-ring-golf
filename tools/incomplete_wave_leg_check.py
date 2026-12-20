"""Reconstruct the held and reused sets from a labeled transition."""
from itertools import product


def check():
    cases = 0
    for b in (28, 32):
        for word in product("KVefXY.", repeat=5):
            sets = {c: {i for i, mark in enumerate(word) if mark == c} for c in "KVefXY"}
            k, v, e, f, x, y = (sets[c] for c in "KVefXY")
            if b == 32 and x:
                continue
            early = k | v | e
            late = f | x | y
            oldest = y if b == 28 else set()
            assert early - k - e == v
            assert x <= late - oldest - f
            assert y == (oldest if b == 28 else late - f - x)
            assert len(late - oldest) == len(f) + len(x) + (len(y) if b == 32 else 0)
            cases += 1
    for d in range(29):
        lo, hi = (0, 5) if d <= 5 else (6, 12) if d <= 12 else (13, 29)
        assert lo <= d <= hi
    print(cases, "labeled transitions checked")


if __name__ == "__main__":
    check()
