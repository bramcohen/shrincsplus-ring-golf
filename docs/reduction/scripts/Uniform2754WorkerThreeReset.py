"""Bounds after a disclosed site, with up to two prescribed turns at the end."""
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import upper


def denominator(b, e, h):
    n = 2**h - (2**(h - b) if b else 0)
    return n - sum(2 * upper(i) * 2**(h - i) for i in range(e, h))


def rate(b, e, h, later, forced, excluded=False):
    """The log ends at h. A site is tested at h+later, after forced final turns."""
    assert 0 <= forced <= later and h >= b
    n = denominator(b, e, h)
    if excluded and h >= e:
        n -= upper(h)
    assert n > 0
    return Q(upper(h + later), n << (later - forced)) if h + later >= e else Q(0)


def sweep():
    seen = Counter()
    best = Counter()
    for b, e in ((0, 9), (0, 10), (4, 11), (5, 11), (6, 11)):
        for h in range(b, 47 + b):
            for d in range(min(4, 46 + b - h) + 1):
                p = rate(b, e, h, d, 0)
                seen["free"] += 1
                best[e] = max(best[e], p)
                if e == 9:
                    if h + d < 9:
                        assert not p
                    elif h + d == 9:
                        assert p == Q(1, 512)
                    elif h + d == 10:
                        assert p <= Q(1, 1020)
                    else:
                        assert p <= Q(17, 32768)
                else:
                    assert p <= Q(1, 1024)
                for k in range(min(2, d) + 1):
                    q = rate(b, e, h, d, k)
                    seen["end"] += 1
                    assert q <= Q(1 << k, 512)
                    best["end"] = max(best["end"], q)
                if d == 2:
                    q = rate(b, e, h, 2, 2, excluded=True)
                    seen["prior"] += 1
                    assert q <= Q(1, 128)
                    best["prior"] = max(best["prior"], q)
    return seen, best


def example():
    # Width 16. The target starts at 0, the other two start at 8.
    lifts = (1, 1024, 1025)
    assert tuple(y >> 7 for y in lifts) == (0, 8, 8)
    for day in range(7):
        x, y, z = (u >> (7 - day) for u in lifts)
        assert x == 0 and y == z and 0 < y <= 512
    assert {(2 * p + b) % 2049 for p in lifts[1:] for b in (0, 1)} >= {0, 1}
    # Earlier target turn one, disclosed cold site at offset 1023.
    # The next nine turns encode 256. At the ninth date the target takes zero.
    residue = (1023 * 512 - 256) % 2049
    assert residue == 1025
    assert [w for w in range(512) if (residue + w) % 2049 == 1025] == [0]
    for h in range(1, 9):
        prefix = 256 >> (9 - h)
        for w in range(1 << h):
            assert (1023 * (1 << h) + w - prefix) % 2049 not in (0, 1024, 1025)
    return Q(1, 512)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    seen, best = sweep()
    assert seen == {"free": 1125, "end": 2675, "prior": 225}
    assert best[9] == Q(1, 512) and best["prior"] == best["end"] == Q(1, 128)
    for group in ("free", "end", "prior"):
        print(group, seen[group])
    print("rates", *(best[e] for e in (9, 10, 11, "end", "prior")))
    print("cold example", example())
