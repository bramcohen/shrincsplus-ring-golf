"""Use diagonal weights and pooled terminal rates beyond a short prefix."""

from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_tags import replay, rounded, solve
from late_direct_rate_layout import compact

I = replay.S.I


def diagonal(pairs):
    out = [1]
    for a, b in pairs:
        out = [x + max(a, b)*y for x, y in zip(out+[0], [0]+out, strict=True)]
    return out


def prices(n, dates, deck):
    cut = n+1 if n <= 8 else 4 if n < 20 else 3
    limit = max(cut, 5)
    profiles = I.patterns(n, cut)
    rows = [(deck[6+j%4], I.V.pool_table(j, n), I.V.fine_table(j, profiles)) for j in dates]

    @cache
    def factor(k, d):
        return I.D**(n-d) * I.WORD**(n-k-d)

    @cache
    def pooled(i, k, d, r):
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
    data = compact(deck)
    sizes = [len(v) for f, row in data.items() if f >= 6
             for key, v in row.fine.items() if sum(key[1:]) < 9]
    print("Retained terminal fine entries", sum(sizes))
    _, caps, units = replay.costs()
    high = cells = 0
    worst = Fraction(0)
    upper = rounded(deck)
    with patch.object(I, "prices", prices):
        for n in range(7, 29):
            amounts, _, _ = solve(n, upper)
            ratio = max(Fraction(x, caps[u, n]) for u, x in amounts.items())
            worst = max(worst, ratio)
            high += sum(ceil(units[u, n]*x) for u, x in amounts.items())
            cells += len(amounts)
            print(n, "margin ppm", (1-ratio)*10**6//1, flush=True)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    print("Worst ppm", (1-worst)*10**6//1, "high", high, "total", total,
          "spare", 1144*2**20-total)
    assert cells == 66 and worst < 1 and total <= 1144*2**20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
