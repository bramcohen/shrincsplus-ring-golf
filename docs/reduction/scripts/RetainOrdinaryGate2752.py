"""Count ordinary digit reads and compare oldest-count collection to direct arrivals."""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import refined, scale


def counts(q):
    windows = groups = before = after = 0
    for k in range(q + 1):
        for x in range(q - k + 1):
            n = q - k - x
            for y in range(n + 1):
                size = 2 * (4 if x else 1) * (4 if y else 1)
                sources = size * (1 + 4 * (n - y))
                groups += size
                windows += sources
                after += size * comb(n + 2, 2)
                before += sources * comb(n + 2, 2)
    return windows, groups, before, after


def oldest(s, num, E, L, masses):
    P, B = 1 + 2 * s * (E + L), 1 + num * (E + L)
    a, b, c = [], [], []
    for z, row in enumerate(masses):
        a.append(sum(row))
        if z:
            b.append(2 * s * (row[1] + (3 if z == 1 else 4) * row[2] + 3 * row[3]))
        if z >= 2:
            c.append(12 * s**2 * row[2])

    def h(f):
        v, power = 0, 1
        for x in reversed(f):
            v = x * power + v * P
            power *= B
        return v

    return h(a) + E * h(b) + E**2 * h(c)


def check(q):
    E = 1 << (16 * q)
    L = E ** (q + 1)
    checks = 0
    for u in (16, 32, 64):
        for step in range(2, 8):
            den, num = scale(u, step)
            for n in range(q + 1):
                for y in range(n + 1):
                    masses = [[(1 << (4 * z + t)) for t in range(4 if z else 1)]
                              for z in range(n - y + 1)]
                    group = oldest(den // 4096, num, E, L, masses)
                    for ty in range(4 if y else 1):
                        direct = sum(w * refined(u, step, n, y, z, ty, tz, q)
                                     for z, row in enumerate(masses) for tz, w in enumerate(row))
                        yellow = refined(u, step, y, y, 0, ty, 0, q)
                        assert group * yellow == direct
                        checks += 1
    print(q, checks, "weighted words")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for q in (6, 12, 14, 20, 28):
        print(q, *counts(q))
    check(6)
