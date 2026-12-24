"""Evaluate the ReadyEnd inequalities directly from ceiling6."""
import re
from collections import Counter
from functools import cache
from math import perm

from Uniform2754WorkerThreeSixInputs import S, G, bank, entry, read
from Uniform2754WorkerThreeSixRank import X, power, raw
from Uniform2754WorkerThreeSixFlow import windows, incoming


@cache
def ceilings():
    data = read(S + "Ceilings")
    records = re.findall(
        r"\| (\d+),(\d+),(\d+),(\d+) => (\d+) \* gridUnit / 10\^36", data
    )
    assert len(records) == 54 and data.count("* gridUnit /") == 54
    return Counter(
        {
            (int(r), int(f), int(c), int(s)): int(v) * G // 10**36
            for r, f, c, s, v in records
        }
    )


@cache
def mask_rows(k, e, l, t):
    # Sum both versions of the rank price at block 7. A due position
    # requires two distinct entrants from the corresponding half.
    assert k + e + l <= 28
    wide = e + l > 5
    _, data = raw(4, wide)
    el = 2 * (t & 3).bit_count()
    ll = 2 * (t >> 2).bit_count()
    if el > e or ll > l:
        return [[0] * (k + e + l + 1) for _ in range(16)]
    fee = perm(e, el) * perm(l, ll) * 2 ** (4 - t.bit_count()) * (1 if t else 4)
    buckets = Counter()
    for mask, r, c, offers in data:
        val = fee * r * power(c, k)
        for lo, hi, prices in offers:
            p = lo ** (e - el) * hi ** (l - ll)
            if t:
                for j in range(4):
                    if t >> j & 1:
                        p *= prices[j]
            buckets[mask] += val * p
    # Signed sum over all supersets of the specified output word.
    for bit in (1, 2, 4, 8):
        for m in range(16):
            if (m & bit) == 0:
                buckets[m] -= buckets[m | bit]
    # A full coefficient uses just the empty projection for every word.
    if wide:
        buckets = Counter({m: buckets[0] for m in range(16)})
    out = [[0] * (k + e + l + 1) for _ in range(16)]
    for m in range(16):
        a = buckets[m]
        assert a >= 0
        row = out[m]
        for s in range(len(row)):
            x = a % X
            a //= X
            assert x < 2**560
            row[s] += x
        assert a == 0
    return out


@cache
def bins(k, e, l, t):
    out = [[0] * (k + e + l + 1) for _ in range(3)]
    for m, row in enumerate(mask_rows(k, e, l, t)):
        target = out[min(2, m.bit_count())]
        for s, weight in enumerate(row):
            target[s] += weight
    return out


@cache
def collect(k, e, l, off):
    c = k + e + l
    P = ceilings()
    z = 0
    for t in range(int(off), 16):
        r = t.bit_count()
        if 2 * r > e + l:
            continue
        for f, row in enumerate(bins(k, e, l, t)):
            for s in range(c - r + 1):
                z += row[s] * P[r, f, c, s]
    return z


def ready():
    seed = bank(16)[0]
    cases = 0
    for k, x, y, z, ty, tz, h in windows():
        packed = incoming(16, 7, 6 - k - x, y, z, ty, tz)
        v = 0
        for d in range(1 + min(4 - k, 6 - k - x)):
            for e in range(d + 1):
                late = d - e
                w = (packed >> (112 * (e + 7 * late))) % 2**112
                v += w * 4096 ** (6 - d) * 23120 ** (6 - k - d) * collect(k, e, late, h)
        # tx can take four values if x>0. The calculation is independent of it.
        cases += 4 if x else 1
        assert v <= entry(seed, h, k), (h, k, x, y, z, ty, tz)
    assert cases == 8358
    print("Seed inequalities", cases)
