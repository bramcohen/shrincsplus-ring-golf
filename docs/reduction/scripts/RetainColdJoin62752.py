"""Replay the exact width-sixteen score with two cold profiles per selector."""
from collections import Counter
from functools import cache
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeWalkFees import hot, cold, terminal_fees
from Uniform2754WorkerThreeMenu import divisor, dot_product, sparse
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMenuRows import front, rear
from Uniform2754WorkerThreeSixInputs import G
from RetainExactSix2752 import walk, score, refined, digits
from RetainRawSupport62752 import raw


@cache
def quote(r, d, m, c, v, limit):
    return sparse(6, c, front(6, d, c, r, m, False), rear(6, v, limit, 4 if r else 2), 2)


@cache
def fee(d, m, r, b, s, p, y, h, degree):
    if degree < 2:
        return 0
    c = 6-b
    scale = divisor(6)
    value = 0
    for (v, j), amount in rank(s, p, y).items():
        limit = min(6, s+p) if v in (4, 8) else 0
        rows = quote(r, d, m, c, v, limit).get(degree, ())
        value += amount * dot_product(6, c-s, h, degree, j, rows)
    return (value*G + scale-1) // scale


@cache
def pay(r, d, m, c, s, x, tx):
    a = Counter()
    n = 6-c-x
    for (t, h, quiet), z in hot(x, tx).items():
        for u in range(n+1):
            for j in range(n-u+1):
                y = t if quiet else max(0, t-1)
                val = z * fee(d, m, r, 6-c, s, t+u, y, c+x+u-h, h+j)
                if val:
                    a[0 if d <= 1 else 2, u, j] += val
    return a


@cache
def joined(k, e, late, off, x, tx):
    a = Counter()
    for (r, d, m, s), amount in raw(k, e, late, off).items():
        for key, z in pay(r, d, m, k+e+late, s, x, tx).items():
            a[key] += amount*z
    return a


def main():
    _, collect = terminal_fees(6)
    states = list(walk(16))[-1][-1]
    groups = {}

    def price(off, k, x, y, z, tx, ty, tz):
        n = 6-k-x
        word = refined(16, 7, n, y, z, ty, tz, 6)
        acc = 0
        for e, late, digit in digits(word, n, 6, 96):
            if k+e+late > 4:
                continue
            key = k, e, late, off, x, tx
            rows = groups[key] = joined(*key)
            total = sum(w * cold(n-e-late, y, z if d == 0 else 0,
                                 ty, tz if d == 0 else 0)[u, j]
                        for (d, u, j), w in rows.items())
            assert total == collect(k, e, late, off, x, y, z, tx, ty, tz)
            acc += digit * 4096**(6-e-late) * 23120**(6-k-e-late) * total
        return acc

    numerator, cost = score(16, states, price)
    stats = len(groups), sum(map(bool, groups.values())), sum(map(len, groups.values()))
    print("groups, nonempty, terms", *stats)
    assert stats == (885, 477, 1842)
    assert ceil(cost * 10**9) == 218599
    print("width", 16, "ticks", 218599, "numerator", numerator)


if __name__ == "__main__":
    main()
