"""Exact Walk terminal panels, combining constant-tail ledger charges."""
from collections import Counter, defaultdict
from functools import cache, lru_cache
from math import factorial, perm
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeMenu import DEN, divisor, sleep, sparse
from Uniform2754WorkerThreeWalkFees import G, cold, front, hot, rank, rear
from RetainRankSeries2752 import terminal_row


@cache
def prices(s, p, y):
    small = []
    tail = Counter()
    for (v, j), fee in rank(s, p, y).items():
        assert j <= s + p
        if j < 6:
            small.append((v, j, fee))
        else:
            tail[v] += fee
    return small, list(tail.items())


def by_count(q, k, minimum):
    """Construct the tariff reader for this one destination count."""
    scale = divisor(q)

    @cache
    def quote(r, d, m, v, limit):
        rows = defaultdict(lambda: defaultdict(list))
        for big in range(1 + int(q > 12)):
            left = front(q, d, k, r, m, bool(big))
            right = rear(q, v, limit, 4 if r else 2, bool(big))
            for degree, group in sparse(q, k, left, right, minimum, bool(big)).items():
                for a, y, x in group:
                    rows[degree][a].append((y, x))
        return {degree: sorted(group.items()) for degree, group in rows.items()}

    @lru_cache(maxsize=240000)
    def line(r, d, m, s, recent, degree, v, j, limit):
        extra = k - s
        value = 0
        for a, row in quote(r, d, m, v, limit).get(degree, ()):
            if a > extra:
                break
            length = q - j - degree - a
            early = max(0, recent - j - a)
            assert early <= length
            term = 0
            for y, x in row:
                term += x * sleep(q, j, length, early, y)
            value += perm(extra, a) * term
        return value << (11 * (3 * q + j))

    @cache
    def tail_line(r, d, m, s, degree, v, limit):
        extra = k - s
        value = 0
        for a, row in quote(r, d, m, v, limit).get(degree, ()):
            if a > extra:
                break
            assert 6 + degree + a <= q
            value += sum(x for y, x in row if not y) * perm(extra, a) << (11 * (4 * q - degree - a))
        return DEN * value

    @cache
    def tariff(r, d, m, s, p, y, recent, degree):
        assert 0 <= s <= k and p + degree <= q - k and recent + degree <= q
        on = s + p
        limit = on if on <= 5 else min(q, 10 if on <= 10 else 11)
        small, tail = prices(s, p, y)
        value = sum(fee * line(r, d, m, s, recent, degree, v, j, limit if v in (4, 8) else 0)
                    for v, j, fee in small)
        value += sum(fee * tail_line(r, d, m, s, degree, v, limit if v in (4, 8) else 0)
                     for v, fee in tail)
        return (value * factorial(degree) * G + scale - 1) // scale

    @cache
    def priced(r, d, m, s, x, tx):
        n = q - k - x
        total = Counter()
        for (t, h, quiet), unit in hot(x, tx).items():
            y = t if quiet else max(0, t - 1)
            for u in range(n + 1):
                p = u + t
                if p > 25:
                    continue
                for l in range(max(0, minimum - h), n - u + 1):
                    total[u, l] += unit * tariff(r, d, m, s, p, y, k + x + u - h, l + h)
        return total

    @cache
    def joined(start, e, off, x, tx):
        parts = [Counter(), Counter()]
        for (r, d, m, s), z in terminal_row(q, start, e, k - start - e, off).items():
            row = parts[d <= 1]
            for j, t in priced(r, d, m, s, x, tx).items():
                if t:
                    row[j] += z * t
        return parts

    def collect(start, e, l, off, x, y, z, tx, ty, tz):
        assert start + e + l == k
        total = 0
        for use_z, group in enumerate(joined(start, e, off, x, tx)):
            if group:
                coeff = cold(q - k - x, y, z if use_z else 0, ty, tz if use_z else 0)
                total += sum(v * coeff[j] for j, v in group.items())
        return total

    return collect
