"""Build the late terminal invoices from the current Sat.satSheet definitions."""

from functools import cache

import Uniform2754WorkerThreeLateTicks as V

WORD = V.T.WORD
D = 4096


def bands(h, old, count, age, y, z, tag):
    """Pairs in Sat.rates. count is n-k-x, h is den/2048."""
    assert y + z <= count and age in (1, 2, 3) and 0 <= tag < 27
    pairs = []
    if age == 1:
        assert not y
        pairs.extend((4 * h if j < 2 else h, 4 * h if not j else h) for j in range(z))
    else:
        ty = tag // 3 % 3
        tz = tag // 9 if age == 3 else 2
        for j in range(y):
            v = 1 if j else 1 << ty
            pairs.append((4 * h if v == 4 else 0, v * h))
        pairs.extend((h if j else h << tz, h) for j in range(z))
    pairs.extend([(old, old)] * (count - y - z))
    return pairs


def triangle(pairs, limit):
    """Coefficients of the bivariate product, indexed by total and first degree."""
    m = min(limit, len(pairs))
    rows = [[0] * (d + 1) for d in range(m + 1)]
    rows[0][0] = 1
    for j, (a, b) in enumerate(pairs):
        for d in range(min(m, j + 1), 0, -1):
            v = rows[d]
            for e, x in enumerate(rows[d - 1]):
                v[e] += b * x
                v[e + 1] += a * x
    return rows


def pooled(h, old, count, r):
    assert 0 <= r <= count
    out = [1] + [0] * count
    for j in range(count):
        v = (4 * h if j < 2 else h) if j < r else old
        for d in range(j + 1, 0, -1):
            out[d] += v * out[d - 1]
    return out


def patterns(n, cut):
    """All detailed shapes used by our choice of terminal invoices.

    The third strip uses only y+z and the number of badges on those two
    cohorts. Representative tags therefore suffice to prepare this set.
    """
    return {
        V.shape(n, x, r, 0, t, o, a, s)
        for x in range(6)
        for r in range(min(n, 8) - x + 1)
        for t in (0, 1, 3, 4, 12, 13)
        for a in range(min(n - x + 1, cut))
        for s in range(a + 1)
        for o in range(2)
    }


def prices(n, dates, deck):
    """Contract a block of dates. Choose between complete sums only."""
    cut = n + 1 if n <= 8 else 4 if n < 20 else 3
    profiles = patterns(n, cut)
    rows = [
        (deck[6 + j % 4], V.pool_table(j, n), V.fine_table(j, profiles)) for j in dates
    ]

    @cache
    def factor(k, d):
        return D ** (n - d) * WORD ** (n - k - d)

    @cache
    def weights(k, r):
        return pooled(D // 2048, 1, n - k, r)

    @cache
    def other(i, k, r):
        return sum(
            w
            * factor(k, d)
            * sum(
                v * pool[s, min(n, k + d + r) - s]
                for rates, pool, _ in rows
                for o, s, v in rates.pool.get((i, k, d), ())
            )
            for d, w in enumerate(weights(k, r))
        )

    @cache
    def rest(i, k, d, e, r):
        return factor(k, d) * sum(
            v * pool[s, min(n, k + d + r) - s]
            for rates, pool, _ in rows
            for o, s, v in rates.fine.get((i, k, e, d - e), ())
        )

    @cache
    def details(k, x, y, z, tag):
        pairs = bands(D // 2048, 1, n - k - x, 3, y, z, tag)
        return triangle(pairs, len(pairs))

    def kept(i, k, x, y, z, t):
        assert k <= 3 and x <= 5 and k + x + y + z <= min(8, n)
        bill = 0
        for d, row in enumerate(details(k, x, y, z, t - t % 3)):
            a = k + d
            for e, w in enumerate(row):
                if not w:
                    continue
                if a < cut:
                    v = factor(k, d) * sum(
                        v * fine[V.shape(n, x, y, z, t, o, a, s)]
                        for rates, _, fine in rows
                        for o, s, v in rates.fine.get((i, k, e, d - e), ())
                    )
                else:
                    v = rest(i, k, d, e, x + y + z)
                bill += w * v
        return bill

    return kept, other


def book(n, b, deck):
    assert 8 <= b <= 10
    kept, other = prices(n, range(4 * b, 4 * b + 4), deck)

    def pay(i, age, k, x, y, z, t):
        base = other(i, k, x + y + z)
        if age == 3 and k <= 3 and x <= 5 and k + x + y + z <= 8:
            return min(base, kept(i, k, x, y, z, t))
        return base

    return pay, lambda i, k: other(i, k, n - k)
