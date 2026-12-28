"""Bound all four terminal rate sums by one formula beyond degree eight."""

from functools import cache
from math import comb, perm
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_invoice_cache as invoices
from late_direct_invoice_cut import I, diagonal, replay
from late_direct_rate_layout import compact


@cache
def mass(i, k, d):
    w = 16*replay.R.R
    return 32*w**(k+1)*sum(
        comb(4, h)*perm(d, 2*h)*(20*w*w)**h*(16*w)**(d-2*h)
        for h in range(i, min(d//2, 3+i)+1)
    )


def check(deck):
    count = removed = 0
    for f in range(6, 10):
        for i in (0, 1):
            for j in range(9, 29):
                for k in range(j+1):
                    d = j-k
                    terms = deck[f].pool.get((i, k, d), ())
                    assert all(s <= j for _, s, _ in terms)
                    assert sum(v for _, _, v in terms) <= mass(i, k, d)
                    if f < 9:
                        removed += len(terms)
                    count += 1
    print("Mass checks", count, "additional pool entries removed", removed)


def prices(n, dates, deck):
    cut = n+1 if n <= 8 else 4 if n < 20 else 3
    limit = max(cut, 5)
    profiles = I.patterns(n, cut)
    rows = [(deck[6+j%4], I.V.pool_table(j, n), I.V.fine_table(j, profiles)) for j in dates]

    @cache
    def factor(k, d):
        return I.D**(n-d) * I.WORD**(n-k-d)

    @cache
    def ceiling(j, r):
        return sum(max(pool[s, min(n, j+r)-s] for s in range(j+1))
                   for _, pool, _ in rows)

    @cache
    def pooled(i, k, d, r):
        if k+d >= 9:
            return factor(k, d)*mass(i, k, d)*ceiling(k+d, r)
        return factor(k, d) * sum(
            v*pool[s, min(n, k+d+r)-s]
            for rates, pool, _ in rows for _, s, v in rates.pool.get((i, k, d), ())
        )

    @cache
    def other(i, k, r):
        return sum(v*pooled(i, k, d, r) for d, v in enumerate(I.pooled(2, 1, n-k, r)))

    @cache
    def prefix(k, x, y, z, t):
        pairs = I.bands(2, 1, n-k-x, 3, y, z, t)
        return I.triangle(pairs, limit-1-k), diagonal(pairs)

    def kept(i, k, x, y, z, t):
        tri, cap = prefix(k, x, y, z, t-t%3)
        r = x+y+z
        total = sum(cap[d]*pooled(i, k, d, r) for d in range(limit-k, len(cap)))
        for d, weights in enumerate(tri):
            a = k+d
            for e, w in enumerate(weights):
                if not w:
                    continue
                total += w*factor(k, d)*sum(
                    v*(fine[I.V.shape(n, x, y, z, t, o, a, s)] if a < cut
                       else pool[s, min(n, a+r)-s])
                    for rates, pool, fine in rows
                    for o, s, v in rates.fine.get((i, k, e, d-e), ())
                )
        return total

    return kept, other


def main(deck):
    check(compact(deck))
    with patch.object(invoices, "prices", prices):
        invoices.main(deck)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
