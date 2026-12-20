"""Finite diagnostics for the stopped-prefix comparison in GapOwnership.

Run with python3 tools/incomplete_stops.py. No archived tables required.
Rates are in units of 1/2048. This checks the point and injection arithmetic,
not the construction of the stopped histories from the ticket law.
"""
from itertools import product
from math import comb, factorial


def overlaps():
    # Enumerate the actual residues in HighSourceAge.meets. The reflected
    # target ends with bit one when the release strictly precedes the miss.
    tests = hits = 0
    exceptions = set()
    for t in range(2, 29):
        c = (t - 1) % 4
        start = t - 1 - c
        for age in range(min(t, 11)):
            release = t - age
            recent = release > start - (8 if c >= 2 else 12)
            base = 2 if recent else 1
            for j in range(11 - age):
                span = 2 ** (age + j)
                tails = range(1, 2**age, 2) if age else [0]
                sites = {(1024 + (h - 1) * 2**j + x) % 2049
                         for h in tails for x in range(2**j + 1)}
                for d in range(-4, 5):
                    tests += 1
                    if sites.isdisjoint(x % 2049 for x in range(d * span, (d + 1) * span)):
                        continue
                    hits += 1
                    prior = 1 if abs(d) <= 1 else 2 if abs(d) == 2 else 4
                    if span * base * prior < 2048:
                        exceptions.add((t, age, d, j, 2048 // span, base))
                    if abs(d) >= 2:
                        if release > start - 8:
                            tag = 4 if abs(d) == 2 else 8
                        elif release > start - 12 and c == 0:
                            tag = 4
                        else:
                            tag = base
                        assert span * tag >= 2048
    assert exceptions == {(t, 0, 1, 9, 4, 2) for t in range(2, 29)}
    print('release windows, hits, exceptions:', tests, hits, len(exceptions))


def preceding_pair():
    # Translate the target at t-1 to zero. Its sibling is at ±1.
    # At t the reflected target is 1, its unvisited sibling 0. For each
    # previous sibling child the ordinary parent is forbidden, so enumerate
    # the other parent and both possible outcomes of its outgoing bit.
    for sibling in (1, -1):
        possible = []
        for bit in (0, 1):
            child = (2 * sibling + bit) % 2049
            parents = [p for p in range(2049) if p != sibling % 2049
                       and (child - 2 * p) % 2049 in (0, 1)]
            assert len(parents) == 1
            possible.append({(2 * parents[0] + b) % 2049 for b in (0, 1)} - {0})
        assert sum(2 in sites for sites in possible) <= 1
    print('preceding repair: at most one selected witness at target + 1')


def moments():
    # Superset of the stopped profiles. At most three 8s, one 4 and
    # arbitrary many 2s and 1s. The array stores 2048^d times M[d].
    profiles = extensions = 0
    for q in range(4, 29):
        for high, mid in product(range(4), range(2)):
            for recent in range(high + mid, q + 1):
                profiles += 1
                counts = (high, mid, recent - high - mid, q - recent)
                rates = (8, 4, 2, 1)
                actual = [1] + [0] * q
                for count, rate in zip(counts, rates):
                    for _ in range(count):
                        for d in range(q, 0, -1):
                            actual[d] += rate * d * actual[d - 1]
                # Independently choose subsets in each class, then order them.
                expected = [0] * (q + 1)
                for a, b, c, e in product(*(range(n + 1) for n in counts)):
                    d = a + b + c + e
                    ways = comb(high, a) * comb(mid, b) * comb(counts[2], c) * comb(counts[3], e)
                    expected[d] += factorial(d) * ways * 8**a * 4**b * 2**c
                assert actual == expected
                for d in range(q):
                    assert actual[d+1] >= (q-d) * actual[d]
                    extensions += 1
    print('profiles, one-step extensions:', profiles, extensions)


if __name__ == '__main__':
    overlaps()
    preceding_pair()
    moments()
