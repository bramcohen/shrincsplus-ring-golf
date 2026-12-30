"""Check the packed recurrence against the directed reference at width 32."""
import argparse
from functools import cache
from math import comb, factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import RetainedIntervals2752 as law
import RetainedTariff2752 as tariff
from RetainedGuardCounts2752 import words

W = 1280
RADIX = 1 << W
UNIT = 1 << 88
FRONT = 1 << 231


def read(x, width, i):
    return (x >> (i*width)) & ((1 << width)-1)


def series(values):
    return sum(x << (W*i) for i, x in enumerate(values))


@cache
def repeat(width):
    return ((1 << (16*width))-1) // ((1 << width)-1)


def inflate(raw, width, h, up):
    span = width+1
    assert 17*span <= W
    row = read(raw, 16*span+9, h)
    e = row >> (16*span)
    x = read(row, 16*span, 0)
    data = (x*repeat(W-span)) & (repeat(W)*((1 << span)-1))
    marked = data & (repeat(W) << width)
    return ((data-marked) << e) + up*(marked >> width)*((1 << e)-1)


@cache
def counts():
    return words.union_counts()


@cache
def terminal(rate, up):
    out = []
    for c, row in enumerate(counts()):
        den = 1020**(c+5)*24*2048**4
        s = sum(n*rate**h*(1020*2048)**(4-h)*(24//factorial(h))
                for h, n in enumerate(row))
        out.append((min(s, den)*2**200 + up*(den-1))//den)
    assert len(out) == 13 and max(out) <= 2**200
    return series(out)


def quote(tables, raw, j, end, up):
    rates, prices, guards, front = raw
    head = (j+1)//4
    v = [read(front, 225, i) for i in range(7)]
    normal = v[0]*128 + sum(v[k+1] << (5-k) for k in range(6))

    def force(i):
        return sum(v[k+1] << (5-k) for k in range(6) if j+k+1 == i)

    def free(i):
        return sum(v[k+1] << (6-d) for k in range(6)
                   for d in range(k+1) if j+d+1 == i)

    assert normal + sum(force(i)+free(i) for i in range(44)) == sum(v)*128 <= FRONT

    @cache
    def pay(z, tag, bit):
        def price(mask):
            if 4*z <= j < 4*z+4 and not (mask >> (j-4*z)) & 1:
                return 0
            active = any(mask >> a & 1 and j < 4*z+a <= 35 for a in range(4))
            if active != bit:
                return 0
            cost = [read(prices, 89, 4*z+a) if mask >> a & 1 else UNIT for a in range(4)]
            if tag == 'free':
                return sum(free(4*z+a)*UNIT*prod(cost[:a]+cost[a+1:]) for a in range(4))
            return prod(cost)
        return series(price(mask) for mask in reversed(range(16)))

    @cache
    def row(book, slot, c, h, m):
        return inflate(tables[book, slot, c, m], law.width(c, m), h, up)

    @cache
    def layer(book, slot, limit, p, c, h):
        extra = int(slot >= 0)
        if c+extra > limit+h:
            return 0
        size = 1 if book == 0 else 15-extra
        first = max(0, h-c-extra)
        last = min(size, max(0, p-c)+1, limit+h-c-extra+1)
        return sum(prod(range(p-c-m+1, p-c+1))*row(book, slot, c, h, m)
                   for m in range(first, last))

    @cache
    def value(z, changed, flag):
        if z == 11:
            return 0 if changed else terminal(read(guards, 8, flag//4), up)
        if changed and z <= head:
            return 0
        book = 0 if z == 0 else 1 if z == 1 else 2 if z < 8 else 3
        _, before, after = law.B.sizes(book)
        limit = end if z < 9 else 33
        p = read(rates, 7, 4*z+flag//2)
        if changed or z == head:
            den = 903
            parts = [(-1, 'free', False, 1), (-1, 'pay', True, FRONT)]
            parts.extend((a, 'pay', False, force(4*z+a)) for a in range(4) if 4*z+a >= 6)
            if z == head:
                parts.append((-1, 'pay', False, normal))
        else:
            den = 672
            parts = [(-1, 'pay', False, 1)]
        out = [0]*(before+1)
        for slot, tag, later, scale in parts:
            if not scale:
                continue
            for bit in (0, 1):
                charge = pay(z, tag, bit)*scale
                if not charge:
                    continue
                nxt = value(z+1, later, (2*flag+bit)%8)
                if not nxt:
                    continue
                for c in range(before+1):
                    vec = sum(layer(book, slot, limit, p, c, h)*read(nxt, W, h)
                              for h in range(after+1))
                    out[c] += vec*charge
        answer = [(read(x, W, 15)+up*((1 << den)-1)) >> den for x in out]
        assert max(answer) <= 1 << (200+15*(11-z))
        return series(answer)

    start = value(0, False, 0)
    weights = series(comb(29, c)*31**max(0, 29-c) for c in reversed(range(34)))
    result = read(start*weights, W, 33)
    for f in (layer, row, pay, value):
        f.cache_clear()
    return result


def compare(tables, data, rows, all_cases):
    checked = 0
    for r in rows:
        for p, e, j, b, h, l in r['cases']:
            if p != law.compact.PREVIOUS[e]:
                continue
            if not all_cases and (e, j, b) not in {(33, 2, 0), (1, 35, 1)}:
                continue
            raw = data[e, j, b]
            assert quote(tables, raw, j, e, True) == h, (e, j, b, True)
            assert (quote(tables, raw, j, p, False) if p else 0) == l, (e, j, b, False)
            checked += 1
    assert checked == (612 if all_cases else 2)
    print(checked, "packed pairs agree")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="verify all 612 pairs")
    args = parser.parse_args()
    tables = {(b, f, c, m): v for b, f, c, m, v in law.witnesses()}
    rows = law.replay(law.compact.early.weights()[32, 29])
    compare(tables, dict(tariff.cases()), rows, args.all)


if __name__ == "__main__":
    main()
