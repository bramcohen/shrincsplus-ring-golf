"""Evaluate all retained counts for a narrow pair of arrival exponents."""
from collections import Counter, defaultdict
from functools import cache
from math import perm
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeSixRank import X, raw
from Uniform2754WorkerThreeWalk import terms
from Uniform2754WorkerThreeWalkFees import selected


def limbs(value, count):
    assert value >= 0
    result = []
    for _ in range(count + 1):
        digit = value & (X - 1)
        assert digit.bit_length() <= 560
        result.append(digit)
        value >>= 576
    assert value == 0
    return result


def signed(data, m, e, l, size):
    combined = defaultdict(int)
    for mask, freq, c, offers in data:
        for v, (lo, hi, prices) in enumerate(offers):
            a = freq * lo**e * hi**l
            for j in range(4):
                if m >> j & 1:
                    a *= prices[j]
            if a:
                combined[mask, c, v] += a
    rows = [[[0] * 16 for _ in range(2)] for _ in range(size)]
    for (mask, c, v), w in combined.items():
        x, y = c & (X - 1), c >> 576
        for pair in rows:
            pair[v][mask] += w
            w = x * w + ((y * w) << 576)
    for pair in rows:
        for buckets in pair:
            for bit in (1, 2, 4, 8):
                for z in range(16):
                    if not z & bit:
                        buckets[z] -= buckets[z | bit]
    return rows


@cache
def series(q, a, e, l):
    assert e + l <= min(q, 5)
    size = q - e - l + 1
    _, data = raw(a, False)
    groups = [[[[0] * 4 for _ in range(2)] for _ in range(2)] for _ in range(size)]
    terminal = [[Counter() for _ in range(3)] for _ in range(size)]
    for m in range(0, 16, 1 << (4 - a)):
        el = 2 * (m & 3).bit_count()
        ll = 2 * (m >> 2).bit_count()
        if el > e or ll > l:
            continue
        fee = perm(e, el) * perm(l, ll) << (4 - m.bit_count())
        rows = signed(data, m, e - el, l - ll, size)
        for k, (first, second) in enumerate(rows):
            for h in range(2):
                d = (m >> 1) | (h << 3)
                p, t = first[d] * fee, second[d] * fee
                assert p >= t >= 0
                z = groups[k][m & 1][h]
                if m:
                    z[2] += p - t
                    z[3] += 2 * t
                else:
                    z[0] += 8 * t
                    z[1] += 4 * (p - t)
            if a != 4:
                continue
            r = m.bit_count()
            prefix = m >> 1
            for word in range(1, 16):
                value = (first[word] + second[word]) * fee * (1 if m else 4)
                if not value:
                    continue
                coeff = limbs(value, k + e + l)
                for d in range(4):
                    if not word >> d & 1 or word % (1 << d) != prefix:
                        continue
                    for s, weight in enumerate(coeff[:k + e + l - r + 1]):
                        if weight:
                            key = (r, d, word - prefix, s)
                            terminal[k][m & 1][key] += weight
                            if m and not m & 1:
                                terminal[k][2][key] += weight
    return groups, terminal


@cache
def ordinary(q, a, k, e, l, inc, seen):
    if e + l > 5:
        return terms(a, k, e, l, inc, seen)
    result = []
    for h, group in enumerate(series(q, a, e, l)[0][k][inc]):
        for t, value in enumerate(group):
            if t < 2 and not seen and not h:
                continue
            for s, v in enumerate(limbs(value, k + e + l)):
                if v:
                    result.append((h, s, 0 if s == k + e + l else t, v))
    return result


def terminal_row(q, k, e, l, off):
    if e + l > 5:
        return selected(k, e, l, off)
    return series(q, 4, e, l)[1][k][off]


def verify(q, boundary):
    count = 0
    for e in range(6):
        for l in range(6 - e):
            maximum = q - e - l
            for k in range(maximum if boundary else 0, maximum + 1):
                for a in range(1, 5):
                    for inc in range(2):
                        for seen in range(2):
                            key = (a, k, e, l, inc, seen)
                            assert ordinary(q, *key) == terms(*key)
                            count += 1
                for off in range(3):
                    assert terminal_row(q, k, e, l, off) == selected(k, e, l, off)
                    count += 1
    print("load", q, "boundary only", boundary, "comparisons", count, flush=True)


if __name__ == "__main__":
    verify(6, False)
    verify(28, True)
