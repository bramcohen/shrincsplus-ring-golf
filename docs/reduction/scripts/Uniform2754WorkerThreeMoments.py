"""Reproduce the terminal moments in Uniform2754WorkerThreeMoments.md."""

import argparse
import sys
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMomentsGuard import guards
from Uniform2754WorkerThreeMomentsRank import kernel

ROOT = Path(__file__).resolve().parents[3]
DEN = (1020 * 32400**2) ** 79


@cache
def tree(r, depth=2):
    if depth == 0:
        return {(False, 0, 0, 0): 1, (True, min(1, r), 0, max(0, r - 1)): -1}
    child = tree(r, depth - 1)
    out = Counter()
    for (p, l, a, d), w in child.items():
        for (q, b, t, e), u in child.items():
            out[p or q, l + p, t + q, d + e + max(a, b)] += w * u
    return out


@cache
def slot(height, cut):
    terms = Counter()
    for turn in (False, True):
        a, b = cut[::-1] if turn else cut
        for (used, left, right, cost), weight in tree(height - 2).items():
            v = (max(0, a - 1), left)
            if turn:
                v = v[::-1]
            sym = used, b == 0, a == 0
            terms[sym, v, cost + max(right, b - 1)] += weight
    return [(s, v, d, w) for (s, v, d), w in terms.items() if w]


def rows(heights, start):
    current = {((), start, 0): 1}
    for height in heights:
        nxt = defaultdict(int)
        for (pat, cut, d), value in current.items():
            for s, v, e, w in slot(height, cut):
                nxt[pat + (s,), v, d + e] += w * value
        current = {k: w for k, w in nxt.items() if w}
    return current


def contracted(A, degree, next_tab, terms, kernels):
    # Accumulate signed powers before applying the rank polynomial.
    reach = defaultdict(lambda: [0] * (degree + 1))
    for (v, d), w in terms:
        r = reach[v]
        for n in range(degree + 1):
            r[n] += w
            w *= A - d
    shifted = [[0] * (degree + 1 - n) for n in range(degree + 1)]
    for v, moments in reach.items():
        tab = next_tab[v]
        for n, row in enumerate(shifted):
            for j in range(n + 1):
                scale = comb(n, j) * moments[n - j]
                if scale:
                    for i in range(len(row)):
                        row[i] += scale * tab[i, j]
    for (c, f), polynomial in kernels.items():
        for n in range(degree + 1 - c - f):
            factor = comb(f + n, f) * 32400**n
            cost = sum(v * t for v, t in zip(polynomial, shifted[n]))
            yield (c, f + n), factor * cost


def block(heights, A, degree, starts, next_tab):
    groups = defaultdict(lambda: defaultdict(list))
    for u in starts:
        for (pat, v, d), w in rows(heights, u).items():
            groups[pat][u].append(((v, d), w))
    result = {u: Counter() for u in starts}
    for pat, entries in groups.items():
        kernels = kernel(pat, degree)
        for u, terms in entries.items():
            for ix, value in contracted(A, degree, next_tab, terms, kernels):
                result[u][ix] += value
    # For n=h-f we have already paid 32400^n in contracted.
    for tab in result.values():
        for c, h in tab:
            tab[c, h] *= 32400 ** (78 - c - h)
    return result


def numerators(root, degree):
    hi = [9, 8, 7, 6]
    lo = [5, 4, 3, 2]
    start = (0, 0)
    cuts = {v for _, v, _ in rows(hi, start)}
    assert len(cuts) == 14
    later = block(lo, 56, degree, cuts, guards(root, degree))
    return block(hi, 179, degree, [start], later)[start]


def differences(nums, degree):
    result = {}
    for c in range(min(degree + 1, 6)):
        r = [nums[c, h] for h in range(degree + 1 - c)]
        for h in range(len(r)):
            result[c, h] = max(0, r[0])
            r = [b - 256 * a for a, b in zip(r, r[1:])]
    return result


def digest(values):
    rows = "".join(f"{c} {h} {v}\n" for (c, h), v in sorted(values.items()))
    return sha256(rows.encode("ascii")).hexdigest()


def terminal(degree):
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    assert 4 <= degree <= 28
    nums = numerators(ROOT, degree)
    raw = {k: n for k, n in nums.items() if k[0] < 6}
    assert len(raw) == sum(degree + 1 - c for c in range(6))
    assert min(raw.values()) == 0
    table = differences(nums, degree)
    assert raw.keys() == table.keys()
    print(
        "degree",
        degree,
        "entries",
        len(table),
        "positive",
        sum(v > 0 for v in table.values()),
    )
    print("numerators", digest(raw))
    print("positive parts", digest(table))
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=6, choices=range(4, 29))
    terminal(parser.parse_args().degree)
