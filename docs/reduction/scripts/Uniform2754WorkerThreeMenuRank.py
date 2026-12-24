"""Last-book directRank via a signed subset sum."""
from functools import cache
from collections import Counter
from Uniform2754WorkerThreeSixRank import cdf, profile

R = 2025
Q = 1 << 500
X = 1 << 560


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
            assert max(a % X + a // X, b % X + b // X) <= 16 * R * 4096
    return vals


@cache
def rank(s, p, t):
    assert 0 <= t <= p and s + p <= 19
    den = R * (16 * R) ** (s + p) * 4096**p
    assert den < X
    data = [
        sum(freq * C**s * A ** (p - t) * B**t for (C, A, B), freq in bucket.items())
        for bucket in hist()
    ]
    out = Counter()
    for j in range(s + p + 1):
        arr = [v % X for v in data]
        data = [v // X for v in data]
        for bit in (1, 2, 4, 8):
            for mask in range(16):
                if not mask & bit:
                    arr[mask] -= arr[mask | bit]
        for m, v in enumerate(arr):
            if v > 0:
                out[m, j] = (Q * v + den - 1) // den
    assert not any(data)
    return out
