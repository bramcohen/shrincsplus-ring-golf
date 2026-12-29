"""Count unpooled load-six tariff calls and their table arguments at width 16."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainSmallFees2752 import keys, panels, fees
from Uniform2754WorkerThreeWalkFees import selected, mask_rows
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMenuRows import front


@cache
def raw(k, e, late, off):
    c = k+e+late
    out = Counter()
    pooled = Counter()
    for m in range(1, 16):
        for d in range(4):
            if not m >> d & 1:
                continue
            lo = m % (1 << d)
            due = 2*lo + (off == 1)
            r = due.bit_count()
            if (off == 2 and not due) or 2*r > e+late:
                continue
            for s, z in enumerate(mask_rows(k, e, late, due)[m][:c-r+1]):
                if z:
                    out[r, d, m, s] += z
                    pooled[r, d, m-lo, s] += z
    assert pooled == selected(k, e, late, off)
    return out


def calls():
    states = keys(16)
    choices = {(r, d, m, k+e+late, s, x, tx)
               for k, e, late, off, x, tx in set(panels(states))
               for r, d, m, s in raw(k, e, late, off)}
    price = set(fees(choices))
    assert (len(states), len(choices), len(price)) == (4855, 5904, 18360)
    return price


def minima(price):
    result = {}
    for d, m, r, b in sorted({k[:4] for k in price}):
        rows = front(6, d, 6-b, r, m, False)
        assert rows == front(6, d, 6-b, r, m-m%(1 << d), False)
        result[d, m, r, b] = min(n for n, _, _ in rows)
    assert Counter(result.values()) == {2: 94, 3: 96, 4: 50, 5: 10}
    return result


def entries(price):
    fronts, rears, ranks = set(), set(), set()
    for d, m, r, b, s, p, y, _, degree in price:
        for a in range(degree+1):
            for i in range(a+1):
                fronts.add((d, m, r, b, a, i))
        for j in range(s+p+1):
            for v in range(16):
                ranks.add((s, p, y, j, v))
        for v, _ in rank(s, p, y):
            limit = min(6, s+p) if v in (4, 8) else 0
            for a in range(6-b-s+1):
                for e in range(a, a+degree+1):
                    for i in range(e+1):
                        rears.add((r, limit, v, a, e, i))
    return fronts, rears, ranks


if __name__ == "__main__":
    price = calls()
    low = minima(price)
    for cap in [0, 2, 6]:
        remaining = {k for k in price if k[-1] >= min(cap, low[k[:4]])}
        print(cap, len(remaining), *map(len, entries(remaining)))
