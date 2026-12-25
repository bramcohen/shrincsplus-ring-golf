"""Evaluate the signed Paired rank polynomials in the terminal replays."""
from collections import Counter
from functools import cache
from math import perm

from Uniform2754WorkerThreeEarlyWords import words as word_counts


@cache
def cdf(book):
    words = word_counts(book)
    limit = max(max(w) for w in words) + 1
    assert limit == [8, 7, 9, 8][book], limit
    a = [0] * 10**4
    for w, count in words.items():
        a[sum(10**i * (v + 1) for i, v in enumerate(w))] += count
    for stride in (1, 10, 100, 1000):
        for i in range(stride, len(a)):
            if (i // stride) % 10:
                a[i] += a[i - stride]
    assert a[-1] == sum(words.values())
    return a


@cache
def projected(book):
    words = word_counts(book)
    n = max(max(w) for w in words) + 1
    d = Counter()
    for w, c in words.items():
        for m in range(16):
            d[tuple(x if m >> j & 1 else n for j, x in enumerate(w))] += c
    return d


@cache
def profile(book):
    """Project onto each subset and compute the two center coefficients."""
    n = [8, 7, 9, 8][book]
    cnt = cdf(book)
    result = []
    for w, r in projected(book).items():
        i = sum(1 << j for j, x in enumerate(w) if x < n)
        a = 0
        y = n * 1111
        for j, x in enumerate(w):
            if x == n:
                a += (8 >> j) * cnt[y]
            y += (x - n) * 10**j
        result.append((i, r, w, a, cnt[y]))
    return result


# A coefficient stride for exact evaluation in the survivor variable.
X = 2**576
LIMIT = 128 * 1445
# Sixteen masks, sixteen words, two versions, and at most eight marked entrants.
assert 16 * 16 * 2 * 1445 * 128 * 28**8 * LIMIT**28 < 2**560 < X


def kind(u, b):
    return 0 if b == 0 else {16: 1, 32: 2, 64: 3}[u] if b == 1 else 4


def offered(book, w, v):
    n = [8, 7, 9][book]
    c = cdf(book)
    rad = c[-1]
    result = []
    for i in range(4):
        x = 16 * rad * (w[i] == n) + (
            0 if v else 32 * c[n * 1111 + 10**i * (w[i] - n)]
        )
        y = n * 1111
        for j in range(i + 1, 4):
            if w[j] == n:
                x += ((16 >> j) << i) * c[y]
            y += 10**j * (w[j] - n)
        result.append(x + (2 << i) * c[y] * X)
    return result


@cache
def power(c, k):
    return c**k


@cache
def raw(a, wide=False):
    """kindAt = a. On wide lines use freeAt, with all four thresholds open."""
    b = 0 if not a else 1 if a < 4 else 2
    start = 4 - a
    rad = cdf(b)[-1]
    data = []
    for mask, r, w, x, y in profile(b):
        if wide and mask:
            continue
        offers = []
        for v in range(2):
            p = offered(b, w, v)
            lo = sum(p[start:2])
            hi = sum(p[max(start, 2) :])
            prices = [128 * rad * (16 * rad + z) for z in p]
            assert x + y <= LIMIT and max(v % X + v // X for v in (lo, hi)) <= LIMIT
            assert all(v % X + v // X <= LIMIT**2 for v in prices)
            offers.append((lo, hi, prices))
        data.append((mask, r, x + y * X, offers))
    assert sum(r for _, r, _, _ in data) <= 16 * 1445
    return rad, data


@cache
def group(a, k, e, l, i, h):
    """Keep the four tags separate. Use the broad rate from six entrants on."""
    assert 0 <= k + e + l <= 28
    wide = e + l > 5
    _, data = raw(a, wide)
    ans = [0, 0, 0, 0]
    for m in range(i, 16, 2):
        if m % (1 << (4 - a)):
            continue
        el = 2 * (m & 3).bit_count()
        ll = 2 * (m >> 2).bit_count()
        if el > e or ll > l:
            continue
        fee = perm(e, el) * perm(l, ll) * 2 ** (4 - m.bit_count())
        d = (m >> 1) | (h << 3)
        # d is the word of outputs. A projection contributes only if it
        # contains d. Each extra coordinate changes the sign once.
        pair = [0, 0]
        for mask, r, c, offers in data:
            if not wide and mask & d != d:
                continue
            val = r * power(c, k)
            if not wide and ((mask ^ d).bit_count() % 2):
                val = -val
            for v, (lo, hi, prices) in enumerate(offers):
                p = lo ** (e - el) * hi ** (l - ll)
                if m:
                    for j in range(4):
                        if m >> j & 1:
                            p *= prices[j]
                pair[v] += val * p
        p, t = (z * fee for z in pair)
        assert p >= t >= 0
        if m:
            ans[2] += p - t
            ans[3] += 2 * t
        else:
            ans[0] += 8 * t
            ans[1] += 4 * (p - t)
    z = []
    for row in ans:
        digits = []
        for s in range(k + e + l + 1):
            digits.append(row % X)
            row //= X
        assert row == 0 and max(digits) < 2**560
        z.append(digits)
    return z


def rate(a, k, e, l, i, j, h):
    v = group(a, k, e, l, i, h)
    return [sum(r) for r in zip(*(v if i or j or h else v[2:]))]


@cache
def book(u, b, phase):
    """Warm book for mask zero of TraceQuote. The same offers make both pairs."""
    assert b in (1, 7) and phase in (0, 2)
    a = kind(u, b)
    hist = [Counter() for _ in range(16)]
    radix, data = raw(a)
    for mask, freq, center, offers in data:
        lo, hi, _ = offers[int(phase == 0)]

        def two(z):
            left, right = z % X, z // X
            assert max(left, right) < 2**20
            return left + (right << 560)

        hist[mask][two(center), two(lo + hi), two(hi)] += freq
    assert all(sum(counts.values()) == radix for counts in hist)
    return [[(r, *key) for key, r in counts.items()] for counts in hist]
