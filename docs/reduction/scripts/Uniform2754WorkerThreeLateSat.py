"""Evaluate the Sat.result recurrence, block 10 back to block zero."""

from functools import cache
from math import comb

import Uniform2754WorkerThreeLateInvoices as I


def grid(u, b):
    if b <= 2:
        return (u if b else 0), 4096 * (u - 1)
    if b == 3:
        return 2 * u - 1, 8192 * (u - 1)
    if b == 4:
        return 32 * u - 31, 131072 * (u - 1)
    return 1, 4096


def index(u, b):
    if b == 0:
        return 0
    if b == 1:
        return {16: 1, 32: 2, 64: 3}[u]
    return 4 if b < 8 else 5


def carry(n, b, age, x, y, z, t, a):
    """The part of depth/shift that does not depend on the outgoing channel."""
    depth = min(3, age + 1) if (b == 0 or a <= 5) and a + x + y <= 9 else 1
    if depth == 1:
        r = x + (z if age == 1 else y)
        return depth, 0, min(n - a, 4 * ((r + 3) // 4)), 0
    if depth == 2:
        return depth, x, min(n - a - x, 4 * ((z + 3) // 4)), 3 * (t % 3)
    rem = min(y, n - x - a)
    return depth, x, rem, 3 * (t % 9 if rem else t % 3)


def advance(n, u, b, deck, Q):
    rates = deck[index(u, b)]
    old, D = grid(u, b)
    word = 16 * rates.radix
    scale = D**n * 4 * word ** (n + 1)
    unit = 1 << max(0, 38 * n + 89 - 240)
    if b >= 8:
        terminal, large = I.book(n, b, deck)

    def pay(invoice, raw):
        return ((invoice + (raw + scale - 1) // scale + 12 + unit - 1) // unit) * unit

    @cache
    def factor(k, d):
        return D ** (n - d) * word ** (n - k - d)

    @cache
    def high(i, k):
        """Whole pooled contribution and the part at k+d>10."""
        if b == 0 or b == 10:
            return 0, 0
        L = n - k
        weights = I.pooled(D // 2048, old, L, L)
        total = tail = 0
        for d, w in enumerate(weights):
            piece = (
                w
                * factor(k, d)
                * sum(v * Q[1](o, s) for o, s, v in rates.pool.get((i, k, d), ()))
            )
            total += piece
            if k + d > 10:
                tail += piece
        return total, tail

    @cache
    def pool(i, k):
        return pay(large(i, k) if b >= 8 else 0, high(i, k)[0])

    @cache
    def dot(i, k, d, e, depth, y, z, tag):
        a = k + d
        return sum(
            v * (Q[1](o, s) if s > 10 else Q[0](o, depth, s, a - s, y, z, t + tag))
            for o, s, t, v in rates.fine.get((i, k, e, d - e), ())
        )

    @cache
    def rows(k, x, y, z, t, age):
        pairs = I.bands(D // 2048, old, n - k - x, age, y, z, t)
        return I.triangle(pairs, 10 - k if b else 0)

    @cache
    def fine(i, age, k, x, y, z, t):
        assert k + x + y + z <= n and (not b or k <= 10)
        invoice = terminal(i, age, k, x, y, z, t) if b >= 8 else 0
        if b == 10:
            return pay(invoice, 0)
        raw = high(i, k)[1]
        for d, row in enumerate(rows(k, x, y, z, t - t % 3, age)):
            nxt = carry(n, b, age, x, y, z, t, k + d)
            raw += factor(k, d) * sum(
                w * dot(i, k, d, e, *nxt) for e, w in enumerate(row) if w
            )
        return pay(invoice, raw)

    return fine, pool


def solve(n, deck):
    """Only blocks zero through four depend on u."""
    shared = None
    for b in range(10, 4, -1):
        shared = advance(n, 16, b, deck, shared)
    for u in (16, 32, 64):
        page = shared
        for b in range(4, -1, -1):
            page = advance(n, u, b, deck, page)
        yield u, sum(
            comb(n, k) * (u - 1) ** (n - k) * page[0](0, 3, k, 0, 0, 0, 0)
            for k in range(n + 1)
        )
