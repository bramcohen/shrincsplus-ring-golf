"""Replay CompleteBand2752.md using the checked-in interior fold."""
import argparse
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import ceil, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeEarlyArcs as A
import Uniform2754WorkerThreeInteriorFold as F

S = F.J.S


@cache
def covers():
    def walk(prefix, end, prior, zero):
        if end == S.WIDTH:
            if 4 <= len(prefix) <= 7:
                yield prefix
            return
        if len(prefix) < 7:
            for v in S.ARCS:
                l, h, age, _ = v
                if prior < l <= end < h and not (zero and age == 0):
                    yield from walk(prefix + (v,), h, end, zero or age == 0)

    ps = tuple(walk((), 0, -1, False))
    assert Counter(map(len, ps)) == {4: 8, 5: 27, 6: 84, 7: 292}
    return ps


def discount(age, x):
    return min(Q(1), Q(7, (2 << age) - 1))


@cache
def direct(lo, hi):
    ps = [p for p in covers() if lo <= len(p) <= hi]
    assert all(i + 2 <= len(p) for p in ps for _, _, i, _ in p)
    amounts = list(A.scan(ps, discount))
    for n in range(12, 11 + hi):
        amounts[n] += 1
    return tuple(amounts)


@cache
def by_size(q, first):
    sums = Counter()
    for p in covers():
        if len(p) < q and min(v[2] for v in p) >= first:
            sums[len(p), p[-1][2] + 1] += 1 / prod(discount(i, x) for _, _, i, x in p)
    return sums


def demand(q, m, g, eta):
    if not g:
        return 0 if m >= 8 else -1
    # Sixteenths of a depth-nine cell.
    return max(0, 64*g - 8*(q+2-m) - 8 - 64*eta)


def price(q, r, m, c, g, falling):
    # Buy another ordered site only while its factor with the
    # prescribed-head surcharge is below one (First, Lemma 2).
    if m > q or c < 0 or c > 120*(q-m):
        return None
    R = 4*g
    d = max(1, R*S.T)
    k = 0
    num, den = falling[m], S.B**m
    while k*120 < c and m+k < q:
        x = max(0, r-m-k)*49*R
        y = S.B*(c-120*k)
        if x*max(d, (k+1)*1024) >= y*d:
            break
        num *= x
        den *= y
        k += 1
    return k, d, num, den


@cache
def menus(q):
    table = defaultdict(Counter)
    for (i, data), cols in S.completions():
        menu = tuple(sorted({(m, g, demand(q, m, g, eta)) for m, g, eta, _ in data}))
        table[i, menu].update(cols)
    return tuple(table.items())


@cache
def tail(q, r):
    return S.sieve(q, r, price=price, menu=menus, demand=demand)


def rho(n):
    if n == 10:
        return Q(0)
    return Q((1 << max(0, n-12))*((1 << (21-n))-1), 1023)


@cache
def extended():
    base = A.direct(False) + (0,)
    return tuple(
        base[n] + (12 <= n < 18) + (S.T*rho(n) if n >= 11 else 0)
        for n in range(21)
    )


@cache
def blend(q, r, first, sizes):
    if sizes:
        lo, hi = sizes
        row = [Q(0)]*7
        for (m, col), v in by_size(q, first).items():
            if not lo <= m <= hi:
                continue
            row[col] += v * Q(prod(max(0, r-i) for i in range(m)), S.B**m)
        row = tuple(ceil(x*S.SCALE) for x in row)
    else:
        row = tail(q, r)[min(first, 2)]
    ordinary, free, forced = F.W.mix(0, row)
    return (ordinary,) + tuple(free[i] for i in range(1, 7)) + tuple(forced[i] for i in range(1, 7))


@cache
def mixer(sizes):
    def mix(q, r, first, triple):
        assert not triple
        return blend(q, r, first, sizes)
    return mix


def subtotal(u, q, sizes):
    if q <= (sizes[0] if sizes else 8):
        return 0
    mix = mixer(sizes)
    extra = direct(*sizes) if sizes else extended()
    # Four-marker covers have maximum age two, five to seven
    # have maximum age five. A longer front remains a valid bound.
    stop = {(4, 4): 4, (5, 7): 7, (4, 7): 10, None: 11}[sizes]
    total = previous = 0
    for e in F.limits_for(q):
        for j in range(1, 28):
            rates = F.P.rates(u, q, e, j, False, cover_price=F.price,
                              extra=extra, front_end=stop)
            total += F.value(u, q, j, False, e, previous, rates, blend=mix)
        previous = e
    return total


def geometry():
    # Reflect the ten turns following j to test the upper boundary.
    for i in range(10):
        r = 1 << i
        for word in range(2*r):
            u = r + word//2
            sites = {u + word%2: ("A", i+1), u + 1 - word%2: ("D", i+1)}
            if i:
                sites[u + (2 if u%2 == 0 else -1)] = ("O", i)
            for t in range(1, i):
                w = 1 << (i-t-1)
                a = 4*w*(u//(4*w)) + 3*w*(1 - (u//(2*w))%2)
                for x in range(a, a+w+1):
                    assert x not in sites
                    sites[x] = ("X", t)
            assert min(sites) >= r and max(sites) <= 2*r
            first_zero = i+2 - (2*r-1-word).bit_length()
            if first_zero == i+2:
                assert sites[2*r] == ("A", i+1)
            else:
                role = "D" if first_zero == i+1 else "O" if first_zero == i else "X"
                assert sites[2*r] == (role, first_zero)
        if i < 9:
            d = 9-i
            # Successors of the non-extreme contacts in this frame.
            assert (2*r-1)*(1 << d) + (1 << (d-1)) <= 1024
            assert r*(1 << d) >= 1 << (d-1)

    # For a fixed head count incident interior sites of each age.
    for n in range(10, 21):
        for age in range(3, 10):
            d = n-1-age
            if not 1 <= d <= 10:
                continue
            counts = [0]*2049
            for x in range(1, 1 << age):
                for v in A.reaches(age, x, n):
                    counts[v%2049] += 1
            mult = max(counts[1536:] if n == 10 else counts)
            assert mult*((1 << (11-d))-1) <= rho(n)*((2 << age)-1)


SPLIT = {(16, 22)}


def check(q):
    total = 0
    for u in (16, 32, 64):
        weight = F.J.weights()[u, q]
        step = weight / (u**q * F.W.ROUND)
        groups = ((4, 4), (5, 7)) if (u, q) in SPLIT else ((4, 7),)
        a = sum(ceil(step*subtotal(u, q, group)) for group in groups)
        b = step*subtotal(u, q, None)
        spill = weight*F.W.spill(u, q)
        ticks = a+ceil(b)+ceil(spill)
        print("width", q, u, a, ceil(b), ceil(spill), ticks, flush=True)
        total += ticks
    return total


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("loads", type=int, nargs="*")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    geometry()
    src = (HERE.parents[2]/"src/Uniform2754CompleteInvoice.lean").read_text()
    ticks = list(map(int, re.search(r"def completeTicks[^[]*\[([\d,]+)\]", src)[1].split(",")))
    assert len(ticks) == 25 and sum(ticks)*10**6 <= 376549258*2**20
    failed = []
    for q in args.loads or range(4, 29):
        assert 4 <= q <= 28
        bound = check(q)
        cap = ticks[q-4]
        print("load", q, bound, cap, cap-bound, flush=True)
        if bound > cap:
            failed.append(q)
    assert not failed, failed


if __name__ == "__main__":
    main()
