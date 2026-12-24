"""Evaluate the menu by total count, fresh count and flagged count."""
from collections import Counter
from functools import cache
from math import factorial
from Uniform2754WorkerThreeMenuGuide import code, invoice, menu, window

PRECISION = 1 << 32
ONE = {(0, 0, 0): 1}


def add(out, terms, weight=1):
    for key, value in terms.items():
        out[key] += value * weight


def product(q, left, right):
    out = Counter()
    for (n, i, h), x in left.items():
        for (m, j, k), y in right.items():
            if n + m <= q:
                out[n + m, i + j, h + k] += x * y
    return out


def push(q, terms, fees, pad, fresh):
    a, b, c, d = fees
    nxt = Counter()
    for (n, s, h), x in terms.items():
        if n >= q:
            continue
        t = 12 if fresh and n == 0 else pad
        nxt[n + 1, s, h] += max(a, t * b) * x
        if b:
            nxt[n + 1, s, h + 1] += b * x
        if c or d:
            nxt[n + 1, s + 1, h] += max(c, t * d) * x
        if d:
            nxt[n + 1, s + 1, h + 1] += d * x
    return nxt


@cache
def split(m):
    f = factorial(m)
    return (PRECISION**m + f - 1) // f


@cache
def cook(q, slot, far, rad, pad, fresh, cap):
    fees = menu(slot, far, rad)
    levels = sorted(fees)

    @cache
    def rec(i, r):
        if r <= 0:
            return ONE
        if i < 0:
            return {}
        h = levels[i]
        action = code(q, slot, h, r)
        if action == 0:
            return ONE
        out = Counter()
        if action == 1:
            for v in levels[: i + 1]:
                row = push(q, rec(i, r - v), fees[v], pad, fresh)
                add(out, row, (PRECISION * min(v, r) + r - 1) // r)
        else:
            assert action == 2
            for m in range(1 + min(q, (r + h - 1) // h)):
                row = rec(i - 1, r - m * h)
                for _ in range(m):
                    row = push(q, row, fees[h], pad, fresh)
                add(out, row, split(m))
        return out

    ans = rec(len(levels) - 1, cap)
    rec.cache_clear()
    return ans


def charge(q, big, usual):
    return max(104, 32 + 6 * (q - 1)) if big else usual


@cache
def first(q, d, count, mu, big):
    pad = charge(q, big, 170)
    withheld = count * ((2 << d) - 2) + mu * (2 << d)
    pol = Counter()
    for far, w in ((False, 512), (True, 256)):
        cap = w - window(q, 7 - d, w) - 2 * q - withheld
        col = cook(q, d, far, 2, pad, False, cap)
        if far:
            add(pol, push(q, col, (1024, 2, 0, 0), pad, False), PRECISION)
        else:
            add(pol, col)
    return pol


@cache
def early(q, d, mu, m, big):
    pad = charge(q, big, 170)
    pol = ONE
    for i in range(d + 1, 4):
        if m >> i & 1:
            cap = invoice(q, 29 + i, q) - mu * (2 << i)
            pol = product(q, pol, cook(q, i + 4, False, 2, pad, False, cap))
    return pol


@cache
def front(q, d, count, r, m, big):
    result = Counter()
    for mu in range(r, min(2 * r, count) + 1):
        result |= product(q, first(q, d, count, mu, big), early(q, d, mu, m, big))
    return result


@cache
def rear(q, v, limit, rad, big=False):
    pad = charge(q, big, 104)
    pol = ONE
    for i in reversed(range(4)):
        if v >> i & 1:
            num = limit if v in (4, 8) else q
            cap = min(invoice(q, 33 + i, n) for n in range(num + 1))
            out = Counter()
            for fresh in (False, True):
                tail = {k: x for k, x in pol.items() if (k[0] == 0) == fresh}
                if tail:
                    prefix = cook(q, 8 + i, False, rad, pad, fresh, cap)
                    add(out, product(q, prefix, tail))
            pol = out
    return pol
