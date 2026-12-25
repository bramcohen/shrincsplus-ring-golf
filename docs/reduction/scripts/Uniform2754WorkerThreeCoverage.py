"""Audit the two-day physical row by enumerating sites, turns and rank bits."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import P, step
from Uniform2754WorkerThreeTwoDays import C0, H0, D0, C1, H1, D1, PROFILES, physical


def parents(site):
    return {p for p in range(P) if site in (step(p, 0), step(p, 1))}


def alternate(sibling, turn, cold, hot):
    out = {}
    for bit in (0, 1):
        site, = parents(step(sibling, bit)) - {sibling}
        out[site] = cold if bit != turn else hot
    assert len(out) == 2
    return out


def audit(a, b):
    y = step(0, a)
    z = step(y, b)
    s = step(0, 1 - a)
    t = step(y, 1 - b)
    first = alternate(s, a, C0, H0)
    last = alternate(t, b, C1, H1)
    direct0, = parents(s) - {0}
    direct1, = parents(t) - {y}
    entry0, = parents(y) - {0}
    entry1, = parents(z) - {y}
    flip = a != b
    assert first[entry1 if flip else direct1] == H0
    assert first.get(direct1 if flip else entry1, 0) == 0

    # Compare every possible history from one off-center site to the row
    # before the shared entry-and-stay category has been removed.
    tests = 0
    for p, u, v, r, w in product(range(1, P), (0, 1), (0, 1), (0, 1), (0, 1)):
        q = step(p, u)
        h = step(q, v)
        actual = first.get(q, 0) | last.get(h, 0)
        if q == s or (r and step(p, 1 - u) == s):
            actual |= D0
        if h == t or (w and step(q, 1 - v) == t):
            actual |= D1
        if p == direct0:
            given, center = D0, False
        elif p == entry0 and q == y:
            given, center = D1 if h != z or w else 0, h == z
        elif first.get(q) == C0:
            given, center = C0, False
        elif q == direct1:
            given, center = D1 | (0 if flip else H0), False
        elif q == entry1:
            given, center = H0 if flip else 0, h == z
        else:
            given, center = last.get(h, 0), False
        assert actual & ~given == 0 and center == (h == z)
        tests += 1

    # Rebuild the mass table from the distinct sites and fair outgoing turns.
    for i, (x, y_mass, z_mass) in enumerate(PROFILES):
        table = Counter()
        table[D0, 0] += x
        table[D1, 0] += x // 4
        for site in set(first) | {direct1, entry1}:
            for v in (0, 1):
                bits = first.get(site, 0) | (D1 if site == direct1 else 0)
                table[bits, int(step(site, v) == z)] += y_mass // 2
        for bits in last.values():
            table[bits, 0] += z_mass
        table[0, 0] += 8192 - x // 4 - sum(table.values())
        expected = Counter()
        for bits, centers, mass in physical(i, flip):
            expected[bits, centers] += mass
        assert table == expected
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the coverage audit")
    count = sum(audit(a, b) for a, b in product((0, 1), repeat=2))
    assert count == 131072
    print("two-day trajectories", count, "mass tables", 12)
