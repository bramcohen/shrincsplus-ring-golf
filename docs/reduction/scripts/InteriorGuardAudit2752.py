"""Compare the Lean guard recurrences with the existing strict terminal generator.

Run from the checkout using python3 -I -B. Only the reference calculation
depends on the legacy scripts. No generated vectors need to be checked in.
"""
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from fractions import Fraction

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def columns():
    source = (ROOT / "src/Alias29ContactsRanks.lean").read_text()
    weights = json.loads(re.search(r"^def weights12 : List Nat := (.*)$", source, re.M)[1])
    assert len(weights) == 165 and sum(weights) == 255
    for k, count in enumerate(weights):
        if count:
            a, b = divmod(k if k < 153 else k + 1, 14)
            for u in range(2):
                for v in range(2):
                    yield u, v, a, b, 22 - a - b, count


def histogram(target, alphabet, sites):
    u, v, a, b, c, _ = target
    leaf, sib, opp = 2 * u + v, 2 * u + 1 - v, 1 - u
    result = [0] * 16
    for x in sites:
        for p, q, i, j, k, mult in alphabet:
            mid = (2 * x + p) % 2049
            other = (2 * x + 1 - p) % 2049
            left, right = (2 * mid + q) % 2049, (2 * mid + 1 - q) % 2049
            s = left == sib or (right == sib and b <= j)
            t = (left == leaf and c <= k) or (right == leaf and j == 13 and c == 0)
            r = mid == opp or (other == opp and a <= i)
            b0 = r or 2 * opp in (left, right)
            b1 = r or 2 * opp + 1 in (left, right)
            result[s + 2 * t + 4 * b0 + 8 * b1] += mult
    assert sum(result) == 1020 * len(sites)
    return result


def guard_counts():
    alphabet = list(columns())
    totals = [[0] * 5 for _ in range(13)]
    for target in alphabet:
        inside = histogram(target, alphabet, (0,))
        outside = histogram(target, alphabet, (512, 513, 1024, 1025, 1536, 1537))
        suffix = [[0] * 15 + [1]]
        for _ in range(4):
            prev = suffix[-1]
            suffix.append([sum(w * prev[i | j] for j, w in enumerate(outside) if i | j != i)
                           for i in range(16)])
        prefix = [1] + [0] * 15
        for c, row in enumerate(totals):
            assert sum(prefix) == 1020**c
            for h, end in enumerate(suffix):
                row[h] += target[-1] * sum(x * y for x, y in zip(prefix, end))
            nxt = [0] * 16
            for i, x in enumerate(prefix):
                for j, y in enumerate(inside):
                    nxt[i | j] += x * y
            prefix = nxt
    return totals


def terminal(counts, g):
    vec = [0] * 5
    for c, row in enumerate(counts):
        rate = sum(Fraction(n * g**h, 1020**(1+c+h) * math.factorial(h) * 2048**h)
                   for h, n in enumerate(row))
        i = min(c, 4)
        vec[i] = max(vec[i], math.ceil(rate * 2**200 / 16**(c-i)))
    return tuple((x, 0) for x in vec)


if __name__ == "__main__":
    counts = guard_counts()
    vectors = [terminal(counts, g) for g in range(18, 175)]
    sys.path.insert(0, str(HERE))
    import Uniform2754WorkerThreeInteriorCheap as reference

    assert counts == reference.guard_counts(False)
    for g, actual in enumerate(vectors, 18):
        assert actual == reference.terminal(g, False), g
    data = json.dumps([counts, vectors], separators=(",", ":")).encode()
    print("65 coefficients and 157 terminal vectors agree")
    print(hashlib.sha256(data).hexdigest())
