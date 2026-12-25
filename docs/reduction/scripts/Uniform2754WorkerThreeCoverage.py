"""Audit the two-day physical row by enumerating sites, turns and rank bits."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import P, step
from Uniform2754WorkerThreeTwoDays import (
    C0, H0, D0, C1, H1, D1, PROFILES, book, covered, physical,
)


def parents(site):
    return {p for p in range(P) if site in (step(p, 0), step(p, 1))}


def alternate(sibling, turn, cold, hot):
    out = {}
    for bit in (0, 1):
        site, = parents(step(sibling, bit)) - {sibling}
        out[site] = cold if bit != turn else hot
    assert len(out) == 2
    return out


def implication(sibling, sites, direct):
    # Immediate depends only on membership of the parents of these two children.
    inputs = [parents(step(sibling, bit)) for bit in (0, 1)]
    relevant = sorted(set.union(*inputs))
    assert set(relevant) == {sibling, *sites} and len(relevant) == 3
    tests = 0
    for send, *present in product((False, True), repeat=4):
        occupied = {p for p, flag in zip(relevant, present, strict=True) if flag}
        hit = sibling in occupied or send
        immediate = all(occupied & row for row in inputs)
        mask = direct if hit else 0
        for p in occupied:
            mask |= sites.get(p, 0)
        assert bool(covered(mask) & direct) == (hit or immediate)
        tests += 1
    return tests


def combine(rows):
    out = Counter()
    for bits, centers, mass in rows:
        out[bits, centers] += mass
    return out


def abstract(w):
    # Independently unfold the two abstract transitions from an off-center start.
    away = ((0, 0, 2045), (1, 0, 2), (0, 1, 1))
    here = ((1, 0, 1024), (w, 1, 1024))
    out = Counter()
    for hit, enter, a in away:
        for second, exit_count, b in (here if enter else away):
            bits = hit * D0 | second * D1
            out[bool(enter and exit_count), bits, exit_count] += a * b
    return out


def coupling(i, flip, w, full):
    # Only the tagged entry followed by a stay can be removed. Other events
    # with the same pair of output coordinates keep their mass.
    ref = abstract(w)
    assert sum(full.values()) == 8192 and sum(ref.values()) == 2048**2
    shared = ref.pop((True, w * D1, 1))
    assert shared == 1024
    if i == 0:
        removed = full.pop((True, w * D1, 1))
        assert removed * 512 == shared
    else:
        assert not any(tag and value for (tag, _, _), value in full.items())
        ref[False, 0, 1] += shared
    assert all(not tag or not value for (tag, _, _), value in full.items())
    assert all(not tag for tag, _, _ in ref)
    assert sum(full.values()) * 512 == sum(ref.values())
    remaining = Counter({(m, c): v for (tag, m, c), v in full.items() if not tag})
    assert remaining == combine(physical(i, flip))
    assert Counter({(m, c): v for (_, m, c), v in ref.items()}) == combine(book(i))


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
    implications = implication(s, first, D0) + implication(t, last, D1)

    # Compare every start to the row before removing shared categories.
    tests = centered = 0
    for p, u, v, r, w in product(range(P), (0, 1), (0, 1), (0, 1), (0, 1)):
        q = step(p, u)
        h = step(q, v)
        actual = first.get(q, 0) | last.get(h, 0)
        if q == s or (r and step(p, 1 - u) == s):
            actual |= D0
        if h == t or (w and step(q, 1 - v) == t):
            actual |= D1
        if p == 0:
            # Share turns through departure. Ignore later abstract gains.
            common = D0 if u != a or r else 0
            if u == a and (v != b or w):
                common |= D1
            assert actual == common and (h == z) == (u == a and v == b)
            centered += 1
            continue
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
    tables = 0
    for i, (x, y_mass, z_mass) in enumerate(PROFILES):
        table = Counter()
        table[False, D0, 0] += x
        for site in set(first) | {direct1, entry1}:
            for v in (0, 1):
                bits = first.get(site, 0) | (D1 if site == direct1 else 0)
                table[False, bits, int(step(site, v) == z)] += y_mass // 2
        for bits in last.values():
            table[False, bits, 0] += z_mass
        for w in (0, 1):
            full = table.copy()
            for u, v in product((0, 1), repeat=2):
                if step(entry0, u) == y:
                    stay = step(y, v) == z
                    full[stay, D1 if not stay or w else 0, int(stay)] += x // 4
            full[False, 0, 0] += 8192 - sum(full.values())
            assert min(full.values()) >= 0
            coupling(i, flip, w, full)
            tables += 1
    return tests, centered, implications, tables


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the coverage audit")
    rows = (audit(a, b) for a, b in product((0, 1), repeat=2))
    totals = tuple(map(sum, zip(*rows, strict=True)))
    assert totals == (131072, 64, 128, 24)
    print("off-center, centered, implication, coupled tables", *totals)
