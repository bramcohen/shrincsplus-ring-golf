"""Last-book directRank via a signed subset sum."""
from functools import cache
from collections import Counter
from Uniform2754WorkerThreeSixRank import cdf, profile

R = 2025
Q = 1 << 500
X = 1 << 560
assert R * (256 * R) ** 28 < X


@cache
def hist():
    vals = [Counter() for _ in range(16)]
    C = cdf(3)
    assert C[-1] == R
    for mask, r, w, a, b in profile(3):
        slots = []
        for i, t in enumerate(w):
            stop = 16 * (R * (t == 8) + C[8888 + (t - 8) * 10**i])
            pos = 8888
            for j in range(i + 1, 4):
                if w[j] == 8:
                    stop += C[pos] << (4 + i - j)
                pos += (w[j] - 8) * 10**j
            slots.append(stop + X * (C[pos] << (1 + i)))
        vals[mask][a + X * b, sum(slots), sum(slots[2:])] += r
    for bucket in vals:
        assert sum(bucket.values()) == R
        for c, a, b in bucket:
            assert sum(v % X + v // X for v in (c, a, b)) <= 620000
            assert c % X + c // X <= 16 * R
            assert max(a % X + a // X, b % X + b // X) <= 256 * R
    return vals


@cache
def rank(s, p, t):
    assert 0 <= t <= p and s + p <= 28
    den = R * (16 * R) ** (s + p) * 4096**p
    data = [
        sum(freq * C**s * A ** (p - t) * B**t for (C, A, B), freq in bucket.items())
        for bucket in hist()
    ]
    return extract(s, p, den, X, data)


def extract(s, p, den, base, data):
    out = Counter()
    for j in range(s + p + 1):
        arr = [v % base for v in data]
        data = [v // base for v in data]
        for bit in (1, 2, 4, 8):
            for mask in range(16):
                if not mask & bit:
                    arr[mask] -= arr[mask | bit]
        for m, v in enumerate(arr):
            if v > 0:
                out[m, j] = (Q * v + den - 1) // den
    assert not any(data)
    return out


def histograms(q):
    """Expand each projected word once for all choices of the three degrees."""
    assert 0 <= q <= 28
    bits = 19 * q + 16
    assert R * (256 * R) ** q < 1 << bits
    result = {}
    for bucket in hist():
        values = [[[0] * (q - t - i + 1) for i in range(q - t + 1)] for t in range(q + 1)]
        for (c, a, b), freq in bucket.items():
            c0, c1 = c % X, c // X
            a0, a1 = a % X, a // X
            b0, b1 = b % X, b // X
            w = freq
            for block in values:
                h = w
                for row in block:
                    z = h
                    row[0] += z
                    for k in range(1, len(row)):
                        z = c0 * z + ((c1 * z) << bits)
                        row[k] += z
                    h = a0 * h + ((a1 * h) << bits)
                w = b0 * w + ((b1 * w) << bits)
        for t, block in enumerate(values):
            for i, row in enumerate(block):
                for s, v in enumerate(row):
                    result.setdefault((s, t + i, t), []).append(v)
    return 1 << bits, result


def all_ranks(degree):
    """Use direct powers for the small loads and a common expansion for the rest."""
    if degree >= 20:
        base, data = histograms(degree)
    for s in range(degree + 1):
        for p in range(degree + 1 - s):
            for t in range(p + 1):
                if degree < 20:
                    row = rank(s, p, t)
                else:
                    den = R * (16 * R) ** (s + p) * 4096**p
                    values = data.pop((s, p, t))
                    assert len(values) == 16
                    row = extract(s, p, den, base, values)
                yield s, p, t, row
