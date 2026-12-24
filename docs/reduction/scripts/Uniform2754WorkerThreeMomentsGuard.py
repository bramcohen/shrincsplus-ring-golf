"""Evaluate the four-test guard sieve in RimArithmetic.Guard."""
from collections import Counter
from functools import cache
from itertools import product
from hashlib import sha256
import re


def guard_ranks(root):
    source = (root / "src" / "Uniform2754RimArithmeticGuard.lean").read_bytes()
    assert (
        sha256(source).hexdigest()
        == "ea3942b826cd940d08e61ab5df79123f1349a07a3e577ac69cd9152f786fc15f"
    )
    text = source.decode()
    raw = text.split("def guardRanks : List GuardRank := [")[1].split("]")[0]
    ranks = [
        (int(i), int(j), 22 - int(i) - int(j), int(w))
        for i, j, w in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", raw)
    ]
    assert len(ranks) == 122 and sum(w for *_, w in ranks) == 255
    assert min(k for _, _, k, _ in ranks) >= 0
    return ranks


def sites(u):
    return (
        (u, 1 - u),
        (1025, 1026 - 2 * u),
        ((2048 + u) % 2049, (2049 - u) % 2049),
        ((2050 + u) % 2049, (2051 - u) % 2049),
        (1024, 1025 - 2 * u),
        (1026, 1027 - 2 * u),
    )


@cache
def hits(a, b, v, x, y, conditions):
    high_i, high_j, high_k, extra = conditions
    leaf = (2 * x + v) % 2049
    sib = (2 * x + 1 - v) % 2049
    r = x == 1 - a or (y == 1 - a and high_i)
    tests = (
        leaf == 2 * a + 1 - b or (sib == 2 * a + 1 - b and high_j),
        (leaf == 2 * a + b and high_k) or (sib == 2 * a + b and extra),
        r or (2 * (1 - a) + 4098 - 2 * x) % 2049 <= 1,
        r or (2 * (1 - a) + 4099 - 2 * x) % 2049 <= 1,
    )
    return sum(1 << i for i, t in enumerate(tests) if t)


def counts(a, b, groups):
    by_site = [[0] * 16 for _ in range(6)]
    for cond, w in groups.items():
        for u, v in product(range(2), repeat=2):
            for row, (x, y) in zip(by_site, sites(u)):
                row[hits(a, b, v, x, y, cond)] += w
    # Subset sums. Read at the complement of the forbidden mask.
    for row in by_site:
        for bit in (1, 2, 4, 8):
            for m in range(16):
                if m & bit:
                    row[m] += row[m ^ bit]
        assert row[15] == 1020
    return zip(*by_site)


def guards(root, degree):
    ranks = guard_ranks(root)
    single = sum(4 * w * w * (1 + (j == 13 and k == 0)) for _, j, k, w in ranks)
    coeff = {cut: Counter() for cut in product(range(3), repeat=2)}
    for i, j, k, w in ranks:
        groups = Counter()
        for x, y, z, t in ranks:
            groups[x >= i, y >= j, z >= k, y == 13 and k == 0] += t
        for a, b in product(range(2), repeat=2):
            for m, (c, base, l0, r0, l1, r1) in enumerate(counts(a, b, groups)):
                # The four-bit complement has the same parity.
                weight = (-1) ** m.bit_count() * w
                for (l, r), terms in coeff.items():
                    h = (
                        base
                        + (l == 0) * l0
                        + (r == 0) * r0
                        + (l < 2) * l1
                        + (r < 2) * r1
                    )
                    terms[c, h] += weight
    out = {}
    for cut, terms in coeff.items():
        terms = [(a, b, w) for (a, b), w in terms.items() if w]
        tab = {}
        for c in range(degree + 1):
            for h in range(degree + 1 - c):
                if c + h <= 1:
                    n = single if c == 1 else 0
                else:
                    n = sum(w * a**c * b**h for a, b, w in terms)
                tab[c, h] = n * 1020 ** (78 - c - h)
        out[cut] = tab
    return out
