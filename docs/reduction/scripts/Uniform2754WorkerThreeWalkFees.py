"""Direct price for each selected word and each combination of window tags."""
from collections import Counter
from functools import cache, lru_cache
from itertools import product

from Uniform2754WorkerThreeMenu import divisor, dot_product, lane, sparse
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMenuRows import first, front, rear
from Uniform2754WorkerThreeSixEntry import mask_rows
from Uniform2754WorkerThreeSixInputs import G


@cache
def options(tag, count):
    """The allowed pair of bits for the factors with prices four and eight."""
    assert 0 <= tag <= 3
    return [
        (a, b)
        for a, b in product(range(2), repeat=2)
        if a + b <= count and (not a or tag in (1, 2)) and (not b or tag in (2, 3))
    ]


@cache
def hot(x, tx):
    result = Counter()
    for a, b in options(tx, x):
        quiet = lane(x, a, b, True)
        full = lane(x, a, b, False)
        assert quiet <= full
        for bit, row in [(True, quiet), (False, full - quiet)]:
            result |= Counter({(t, h, bit): v for (t, h), v in row.items()})
    return result


@cache
def cold(n, Y, Z, ty, tz):
    """Take a separate maximum at every coefficient after decoding each flag."""
    result = Counter()
    for a, b in options(ty, Y):
        for c, d in options(tz, Z):
            if a + b + c + d > n:
                continue
            y = min(Y, n - c - d)
            z = min(Z, n - y)
            assert a + b <= y and c + d <= z
            factors = (
                [(1, 1)] * (n - y - z)
                + [(1, 2)] * (z - c - d)
                + [(1, 4)] * c
                + [(1, 8)] * d
                + [(2, 2)] * (y - a - b)
                + [(4, 4)] * a
                + [(8, 8)] * b
            )
            row = Counter({(0, 0): 1})
            for left, right in factors:
                new = Counter(row)
                for (u, l), v in row.items():
                    new[u + 1, l] += left * v
                    new[u, l + 1] += right * v
                row = new
            assert sum(row.values()) <= 17**n < 2**128
            result |= row
    return result


@cache
def selected(k, e, l, off):
    """Pool the output words only when d, the upper bits, and the tariff match."""
    c = k + e + l
    out = Counter()
    for m in range(1, 16):
        for d in range(4):
            if not (m >> d & 1):
                continue
            prefix = m % (1 << d)
            due = 2 * prefix + (off == 1)
            if off == 2 and due == 0:
                continue
            r = due.bit_count()
            if 2 * r > e + l or e + l >= 26 + 2 * r:
                continue
            for s, z in enumerate(mask_rows(k, e, l, due)[m][: c - r + 1]):
                if z:
                    out[r, d, m - prefix, s] += z
    return out


def terminal_fees(q):
    """Build the final contraction for this load, with caches local to the run."""
    assert 3 <= q <= 28
    scale = divisor(q)
    minimum = 2 if q <= 7 else int(q <= 19)
    for d, k, big in product(range(4), range(q + 1), range(1 + int(q > 12))):
        # A paid word has at most four bits, and front uses mu at most twice that.
        for mu in range(min(k, 8) + 1):
            row = first(q, d, k, mu, big)
            assert all(n >= minimum and fresh == 0 for n, fresh, _ in row)

    @cache
    def quote(r, d, m, k, v, limit):
        left = front(q, d, k, r, m, False)
        right = rear(q, v, limit, 4 if r else 2)
        rows = sparse(q, k, left, right, minimum)
        if q > 12:
            left = front(q, d, k, r, m, True)
            right = rear(q, v, limit, 4 if r else 2, True)
            for D, group in sparse(q, k, left, right, minimum, True).items():
                rows[D].extend(group)
        return rows

    @lru_cache(maxsize=240000)
    def line(r, d, m, k, s, recent, D, v, j, limit):
        rows = quote(r, d, m, k, v, limit).get(D, ())
        return dot_product(q, k - s, recent, D, j, rows)

    @cache
    def tariff(r, d, m, k, s, p, y, recent, D):
        on = s + p
        limit = on if on <= 5 else min(q, 10 if on <= 10 else 11)
        value = sum(
            fee * line(r, d, m, k, s, recent, D, v, j, limit if v in (4, 8) else 0)
            for (v, j), fee in rank(s, p, y).items()
        )
        return (value * G + scale - 1) // scale

    @cache
    def priced(r, d, m, k, s, x, tx):
        # Leave the two cold exponents u and l for the final dot product.
        n = q - k - x
        total = Counter()
        for (t, h, quiet), unit in hot(x, tx).items():
            for u in range(n + 1):
                p = u + t
                for l in range(n - u + 1):
                    D = l + h
                    if D < minimum or p > 25:
                        continue
                    y = t if quiet else max(0, t - 1)
                    total[u, l] += unit * tariff(r, d, m, k, s, p, y, k + x + u - h, D)
        return total

    @cache
    def joined(k, e, l, off, x, tx):
        # d<=1 lets the third age enter the cold profile.
        parts = [Counter(), Counter()]
        for (r, d, m, s), z in selected(k, e, l, off).items():
            row = parts[d <= 1]
            for j, t in priced(r, d, m, k + e + l, s, x, tx).items():
                if t:
                    row[j] += z * t
        return parts

    def collect(k, e, l, off, x, y, z, tx, ty, tz):
        n = q - k - e - l - x
        total = 0
        for use_z, group in enumerate(joined(k, e, l, off, x, tx)):
            if group:
                coeff = cold(n, y, z if use_z else 0, ty, tz if use_z else 0)
                total += sum(v * coeff[j] for j, v in group.items())
        return total

    return minimum, collect
