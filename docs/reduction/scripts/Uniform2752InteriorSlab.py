"""Count shared interior operators and test a packed small-count contraction."""

from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorFrozen as driver

F = driver.F
U, R = F.U, F.R
BITS = 800
DIGIT = (1 << BITS) - 1


def shape(book, support, force, hi, lo, q):
    k, _ = F.limits(book)
    _, _, after = F.W.sizes(book)
    a = min(q, k - 1 + (4 if support else 0) + int(force >= 0))
    return book, support, force, min(a, hi), min(a, lo), a


def dims(key):
    book, _, _, _, lo, a = key
    k = min(a + 1, F.limits(book)[0])
    h = min(a, F.W.sizes(book)[2]) + 1
    return k, h, 1 + int(lo > 0)


def transport_counts(guard):
    def pareto(rows):
        kept = []
        for row in sorted(set(rows), key=sum, reverse=True):
            if not any(all(x >= y for x, y in zip(other, row, strict=True))
                       for other in kept):
                kept.append(row)
        return len(kept)

    initial, layers = F.X.F.graph(guard)
    paths = list(initial) if guard else [((),)]
    later = []
    for lag, forms, edges in layers:
        if lag <= 13:
            paths = [tuple(row + forms[j] for row in paths[i]) for i, j in edges]
        else:
            later.append(pareto(forms))
    joint = [v for choices in paths for v in choices]
    return len(joint), pareto(joint), later


def count(plan):
    templates = set()
    tails = set()
    calls = Counter()
    for group, index in zip(driver.groups(), plan, strict=True):
        u, q, j, triple = group
        first = next(i for i, z in enumerate(F.X.basic(u, q)) if z)
        prev = 0
        for e in driver.caps(q, index):
            for b in range(11):
                book = min(2, b) if b < 8 else 3
                support = sum(1 << d for d in range(4) if 4*b+d >= first)
                local = [d for d in range(4) if j < 4*b+d <= j+(2 if triple else 6)]
                flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
                hi = F.J.cap(u, b, e)
                lo = F.J.cap(u, b, prev) if prev else 0
                for force in [-1] + [d for d in local if support >> d & 1]:
                    key = shape(book, support, force, hi, lo, q)
                    templates.add(key)
                    tails.add((book, support, force, hi, lo, q))
                    n = len({f >> 1 for f in flags})
                    calls["plain" if force < 0 else "forced"] += n
                    calls["splits"] += len(flags) * (1 + (len(local) if force < 0 else 0))
            prev = e
    print("Templates by book", sorted(Counter(t[0] for t in templates).items()))
    print("Tail templates by book", sorted(Counter(t[0] for t in tails).items()))
    print("Calls before numeric deduplication", calls)
    print("Transport", transport_counts(False), transport_counts(True))


def falling(base, start, stop):
    # Coefficients in x of product (x + (base-i)*U).
    poly = [1]
    for i in range(start, stop):
        r = (base - i)*U
        assert r >= 0
        poly = [v*r+w for v, w in zip(poly+[0], [0]+poly, strict=True)]
    return poly


@lru_cache(maxsize=12)
def template(key):
    book, support, force, hi, lo, a = key
    k, nh, nt = dims(key)
    forced = int(force >= 0)
    out = defaultdict(int)
    for c in range(k):
        for m in range(5 if support else 1):
            if c+m+forced > a:
                continue
            if forced:
                terms = [(force, m, R.DEN // U**m, falling(a-c, 0, m))]
            elif m:
                scale = (R.ORDER // m) * U**(R.ARRIVALS-m)
                terms = [(d, m-1, scale, falling(a-c, 1, m))
                         for d in range(4) if support >> d & 1]
            else:
                terms = [(-1, 0, R.DEN, [1])]
            for h in range(min(nh, c+m+forced+1)):
                exits = c+m+forced-h
                if exits > hi:
                    continue
                tag = int(lo > 0 and exits > lo)
                lane = (tag*k+c)*nh+h
                for d, order, scale, poly in terms:
                    raw, _ = F.masks(book, support, d)[c, h, order]
                    for mask in range(16):
                        field = (raw >> (R.FIELD * mask)) & R.MASK
                        if not field:
                            continue
                        word = (field * scale) << (BITS * (mask*k*nh*nt + lane))
                        for r, mult in enumerate(poly):
                            val = word * mult
                            if forced or not m:
                                out[-1, r] += val
                            else:
                                out[-1, r] += val * ((a-c)*U)
                                out[d, r] += val
    return dict(out)


def packed(key, sites):
    _, support, _, _, _, a = key
    x = max(sites) - a*U if support else 0
    assert x >= 0
    return sum(word * x**r * (1 if d < 0 else sites[d]-a*U)
               for (d, r), word in template(key).items())


def extract(z, i):
    return (z >> (BITS*i)) & DIGIT


def split(key, raw, slots, rel, free, last):
    k, nh, nt = dims(key)
    size = k*nh*nt
    width = size*BITS
    required = 1 << rel if 0 <= rel < 4 else 0
    quiet = ((raw >> (required*width)) & ((1 << width)-1)) * F.COST**4
    z = raw
    for bit in reversed(range(4)):
        half = (1 << bit)*width
        low = z & ((1 << half)-1)
        high = z >> half
        if required == 1 << bit:
            z = high * F.COST
        elif free == 1 << bit:
            z = (low+high) * F.COST
        else:
            z = low * F.COST
            for j in range(k if bit < rel else nh):
                mask = field_mask(k, nh, nt, bit, bit < rel, j)
                fee = slots[bit].excluding(j)
                assert 0 <= fee < 1 << 90
                z += (high & mask) * fee
    return (z, 0) if last else (quiet, z-quiet)


@lru_cache(maxsize=1024)
def field_mask(k, nh, nt, bit, pre, j):
    return sum(DIGIT << (BITS*i) for i in range(k*nh*nt*(1 << bit))
               if (i // nh % k if pre else i % nh) == j)


TAIL_BITS = 544


@lru_cache(maxsize=64)
def tail_template(book, support, force, hi, lo, q):
    k, l = F.limits(book)
    _, before, after = F.W.sizes(book)
    forced = int(force >= 0)
    z = sum(2 << d for d in range(4) if support >> d & 1)
    x = 16 * support.bit_count() - z
    power = [1]
    if forced:
        power = F.step(power, 16 - (2 << force), 2 << force)
    out = [0] * (15 - forced)
    for c in range(min(before, q) + 1):
        v = power
        for m in range(15 - forced if support else 1):
            if c + m + forced > q:
                break
            if c >= k or m >= F.SMALL:
                div = 16**(c+m+forced) * F.RATIO**max(c-k, 0)
                div *= (2*F.B*U)**m * F.factorial(m)
                scale, rem = divmod(F.MASS, div)
                assert not rem
                for h, n in enumerate(v[:after+1]):
                    d = c+m+forced-h
                    if n and d <= hi:
                        tag = int(lo > 0 and d > lo)
                        lane = (tag*(k+1) + min(c,k))*(l+1) + min(h,l)
                        coeff = (scale*n*F.RATIO**max(h-l,0)) << (TAIL_BITS*lane)
                        for r in range(m+1):
                            out[r] += coeff * comb(m,r) * ((q-min(c,k))*U)**(m-r)
            v = F.step(v, x, z)
        power = F.step(power, 15, 1)
    return tuple(out)


def check_tail(book, support, force, hi, lo, q, p):
    words = tail_template(book, support, force, hi, lo, q)
    x = p-q*U if support else 0
    assert x >= 0
    value = sum(w*x**i for i,w in enumerate(words))
    k, l = F.limits(book)
    old = {}
    for c,h,tag,row in F.tail(book,support,force,hi,lo):
        lane = ((tag if lo else 0)*(k+1)+c)*(l+1)+h
        old[lane] = sum(n*max(0,p-c*U)**m for m,n in row)
    for lane in range((1+int(lo > 0))*(k+1)*(l+1)):
        actual = value >> (lane*TAIL_BITS) & ((1 << TAIL_BITS)-1)
        assert actual <= old.get(lane,0)
    assert value >> ((1+int(lo > 0))*(k+1)*(l+1)*TAIL_BITS) == 0


def check(q, j, triple, e, prev, u=16):
    rates = F.P.rates(u, q, e, j, triple, cover_price=F.price)
    checked = 0
    for b in range(11):
        book = min(2, b) if b < 8 else 3
        hi = F.J.cap(u, b, e)
        lo = F.J.cap(u, b, prev) if prev else 0
        i = 4*b
        rel = min(4, max(-1, j-i))
        for f in (range(1 << min(3,b)) if b <= 9 else (0,2,4,6)):
            sites = rates.arrivals[f >> 1][i:i+4]
            slots = tuple(v[f] for v in rates.slots[i:i+4])
            support = sum(1 << d for d, p in enumerate(sites) if p)
            local = [d for d in range(4) if j < i+d <= j+(2 if triple else 6)]
            for force in [-1] + [d for d in local if sites[d]]:
                key = shape(book, support, force, hi, lo, q)
                k, nh, nt = dims(key)
                check_tail(book, support, force, hi, lo, q, max(sites))
                raw = packed(key, sites)
                ref = F.core(book, sites, force, hi, lo)
                expected = {(c, h, tag if lo else 0): row for c, h, tag, row in ref}
                for free in [0] + ([1 << d for d in local] if force < 0 else []):
                    left, right = split(key, raw, slots, rel, free, b >= 9)
                    fees = tuple(tuple(s.excluding(n) if t != rel else F.COST
                                       for n in range(max(k, nh))) for t,s in enumerate(slots))
                    quiet = None if b >= 9 else (1 << rel if 0 <= rel < 4 else 0)
                    for lane in range(k*nh*nt):
                        tag, c = divmod(lane // nh, k)
                        h = lane % nh
                        row = expected.get((c, h, tag), (0,)*16)
                        fields = tuple(extract(raw, m*k*nh*nt+lane) for m in range(16))
                        assert all(x <= y for x, y in zip(fields, row, strict=True))
                        if q >= F.limits(book)[0]-1 + (4 if support else 0) + int(force >= 0):
                            assert fields == row
                        charges = R.masks(fees, rel, c, h)
                        assert R.split(fields, charges, quiet, free) == (
                            extract(left, lane), extract(right, lane))
                    checked += 1
    print("Verified splits", q, j, triple, e, prev, checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if len(sys.argv) == 2:
        count(driver.load_plan(Path(sys.argv[1])))
    else:
        check(22, 7, False, 1, 0)
        check(22, 11, False, 4, 2)
        check(28, 27, True, 28, 8)
        check(5, 3, False, 5, 2)
