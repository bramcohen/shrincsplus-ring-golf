"""Check pooling from degree six under a common weighted direct allowance."""

from functools import cache
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_invoice_cache as invoices
import late_direct_tags as tags
from late_direct_middle import I, LEVEL_BITS, S, diagonal, original, quantized, replay, reuse
from late_direct_uniform_mass import bound, common


def limits(n):
    return (5 if n <= 10 else 6 if n <= 13 else 7), 7


def advance(n, u, b, deck, following):
    if b in (0, 10):
        return original(n, u, b, deck, following)
    rates = deck[S.index(u, b)]
    old, D = S.grid(u, b)
    word = 16*rates.radix
    scale = D**n * 4 * word**(n+1)
    unit = 1 << (38*n-151)
    if b >= 8:
        terminal, large = I.book(n, b, deck)

    def pay(invoice, raw):
        return ((invoice+(raw+scale-1)//scale+12+unit-1)//unit)*unit

    @cache
    def factor(k, d):
        return D**(n-d)*word**(n-k-d)

    @cache
    def high(i, k):
        ws = I.pooled(D//2048, old, n-k, n-k)
        terms = [w*factor(k, d)*sum(v*following[1](o, s)
                                   for o, s, v in rates.pool.get((i, k, d), ()))
                 for d, w in enumerate(ws)]
        return sum(terms), sum(terms[max(0, 11-k):])

    @cache
    def pool(i, k):
        return pay(large(i, k) if b >= 8 else 0, high(i, k)[0])

    @cache
    def middle(i, k, d, r):
        j = k+d
        assert 6 <= j <= 10
        return factor(k, d)*sum(
            v*following[0](o, 1, s, j-s, 0, r, 2 if j > s else 0)
            for o, s, v in rates.pool.get((i, k, d), ())
        )

    @cache
    def low(i, k, d, e, age, y, z, tag):
        return sum(v*following[0](o, age, s, k+d-s, y, z, t+tag)
                   for o, s, t, v in rates.fine.get((i, k, e, d-e), ()))

    @cache
    def weights(k, x, y, z, tag, age):
        pairs = I.bands(D//2048, old, n-k-x, age, y, z, tag)
        return I.triangle(pairs, 5-k) if k <= 5 else [], diagonal(pairs)

    @cache
    def fine(i, age, k, x, y, z, tag):
        assert k+x+y+z <= n and k <= 10
        tri, cap = weights(k, x, y, z, tag-tag%3, age)
        raw = high(i, k)[1]
        for d, row in enumerate(tri):
            carry = S.carry(n, b, age, x, y, z, tag, k+d)
            raw += factor(k, d)*sum(w*low(i, k, d, e, *carry) for e, w in enumerate(row) if w)
        for d in range(max(0, 6-k), min(len(cap), 11-k)):
            a, yy, r, t = S.carry(n, b, age, x, y, z, tag, k+d)
            assert (a, yy, t) == (1, 0, 0)
            raw += cap[d]*middle(i, k, d, r)
        return pay(terminal(i, age, k, x, y, z, tag) if b >= 8 else 0, raw)

    return fine, pool


def evaluate(deck):
    low, caps, units = replay.costs()
    upper = reuse(deck)
    exact = I.V.T.level
    stored = {}
    bills = {(n, b, t): {} for n in range(7, 29) for b in range(8, 11) for t in (0, 1)}

    @cache
    def level(j, d, a, r):
        x = exact(j, d, a, r)
        return quantized(x, LEVEL_BITS) if x else 0

    def book(n, dates, data):
        return invoices.store(n, dates, data, bills)

    cells = {}
    with patch.object(I, "prices", book), patch.object(I.V.T, "level", level), \
            patch.object(S, "advance", advance), patch.object(tags, "limits", limits), \
            patch.object(invoices, "prices", common.prices), patch.object(common, "mass", bound):
        for n in range(7, 29):
            amounts, stored[n], visits = tags.solve(n, upper)
            for k, u in enumerate((16, 32, 64)):
                x = amounts[u]
                cells[k, n] = x, ceil(units[u, n]*x)
            print(n, "visits", sum(visits), flush=True)
    direct = low + sum(t for _, t in cells.values())
    total = direct + 89_609_654 + 384_789_314
    print("Cells", len(cells), "direct", direct, "total", total, "spare", 1144*2**20-total)
    assert len(cells) == len(caps) == 66 and direct <= 723_609_753 and total <= 1144*2**20
    return cells, stored, bills


def main(deck):
    _, stored, bills = evaluate(deck)
    invoices.measure(stored, bills)
    tags.estimate(stored)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
