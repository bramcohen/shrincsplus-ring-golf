"""Bound the interior by grouping large counts of centers and arrivals."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache, partial
from hashlib import sha256
from math import ceil, factorial, lcm, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInterior as J
from Uniform2754WorkerThreeEarlyPrices import ALPHA, COST, SHAPE, UNIT, WEIGHT, B, U
from Uniform2754WorkerThreeEarlySieve import ceildiv
from Uniform2754WorkerThreeInterior import P, R, W

X = P.P
GROUPS = (0, 0, 0, 0, 1, 1, 2, 3)
COMMON = lcm(*SHAPE)
PRICES = 1 << 20


def pack(lines):
    keys = sorted(set().union(*lines))
    bound = max(sum(n * UNIT ** len(k) for k, n in row.items()) for row in lines)
    shift = bound.bit_length()
    return (
        len(lines),
        shift,
        tuple(
            (k, sum(row.get(k, 0) << (i * shift) for i, row in enumerate(lines)))
            for k in keys
        ),
    )


def unpack_max(column, prices):
    count, shift, pairs = column
    x = sum(n * prod(prices[t] for t in key) for key, n in pairs)
    mask = (1 << shift) - 1
    return max((x >> (shift * i)) & mask for i in range(count))


def covers(v, w):
    return all(v.get(k, 0) >= n for k, n in w.items())


@cache
def tariff(q, coverage):
    terms, row, matrix = X.expansion(q, coverage)
    fees = Counter()
    for i, a in row:
        top = tuple(w for w in terms[i] if w >= 6)
        small = tuple(w for w in terms[i] if w < 6)
        if small:
            for w in small:
                fees[top, w, len(small)] += a * (12 // len(small))
        else:
            fees[top, 0, 0] += 12 * a
    groups = [[] for _ in range(5)]
    for chosen, line in matrix:
        k = len(chosen)
        scale = prod(COMMON // SHAPE[x] for x in chosen)
        p = Counter()
        for i, a in line:
            rest = list(terms[i])
            for w in chosen:
                rest.remove(w)
            p[tuple(GROUPS[x] for x in rest)] += scale * a
        if not any(covers(v, p) for v in groups[k]):
            groups[k] = [v for v in groups[k] if not covers(p, v)] + [p]
    return tuple(fees.items()), tuple(pack(rows) for rows in groups[1:])


@lru_cache(maxsize=32768)
def price(q, coverage, y):
    fees, columns = tariff(q, coverage)
    v = y[2:]
    assert len(v) == 8 and 0 < min(y) <= max(y) < UNIT
    x = (max(v[:4]), max(v[4:6]), v[6], v[7])
    h = sum(n * prod(v[t] for t in a) * v[w] ** d for (a, w, d), n in fees)
    h = ceildiv(h, 12) + (y[0] + y[1]) * WEIGHT * UNIT**3
    scale = max(
        X.root(ceildiv(unpack_max(col, x) * (ALPHA * PRICES) ** r, h * COMMON**r), r)
        for r, col in enumerate(columns, 1)
    )
    donors = tuple(ceildiv(u * ALPHA * WEIGHT * UNIT**3, h) for u in y[:2])
    donors += tuple(
        ceildiv(w * u * scale, PRICES) for w, u in zip(SHAPE, v, strict=True)
    )
    return donors, ceildiv(h * COST, WEIGHT * UNIT**4)


CENTERS = (29, 7) + (4,) * 10
RATIO = 16
SMALL = 5
MASS = factorial(14) << 416
DEN = MASS * COST**4
assert MASS % R.MASS == 0


def step(v, x, y):
    return [v[0] * x] + [a * x + b * y for a, b in zip(v[1:], v)] + [v[-1] * y]


def limits(book):
    return CENTERS[book], CENTERS[book + 1]


@cache
def tail(book, support, force, hi, lo):
    """Group the mask-free terms by entering count, ending count and exit test."""
    k, l = limits(book)
    _, before, after = W.sizes(book)
    forced = int(force >= 0)
    z = sum(2 << i for i in range(4) if support >> i & 1)
    x = 16 * support.bit_count() - z
    out = {}
    power = [1]
    if forced:
        power = step(power, 16 - (2 << force), 2 << force)
    for c in range(min(before + 1, 29)):
        v = power
        for m in range(15 - forced if support else 1):
            if c >= k or m >= SMALL:
                div = 16 ** (c + m + forced) * RATIO ** max(c - k, 0)
                div *= (2 * B * U) ** m * factorial(m)
                scale, r = divmod(MASS, div)
                assert not r
                for h, n in enumerate(v[: after + 1]):
                    d = c + m + forced - h
                    if n and d <= hi:
                        dest = min(c, k), min(h, l), int(not lo or d > lo)
                        row = out.setdefault(dest, Counter())
                        row[m] += scale * n * RATIO ** max(h - l, 0)
            v = step(v, x, z)
        power = step(power, 15, 1)
    return tuple((c, h, tag, tuple(row.items())) for (c, h, tag), row in out.items())


@cache
def masks(book, support, force):
    n, _, after = W.sizes(book)
    k, _ = limits(book)
    forced = int(force >= 0)
    count = SMALL if support else 1
    stride = (n * (16 * n) ** (k + count - 2 + forced) * 4 ** (count - 1)).bit_length()
    mask = (1 << stride) - 1
    width = (1 << (stride * (after + 1))) - 1

    def word(v):
        return v[0] + (v[1] << stride)

    data = [[[0] * 16 for _ in range(count)] for _ in range(k)]
    for bitset, group in enumerate(W.CH.profiles(book)):
        for v, mult in group.items():
            enter = word(v[0])
            arrive = sum(word(v[l + 1]) for l in range(4) if support >> l & 1)
            start = mult * (word(v[force + 1]) if forced else 1)
            for row in data:
                a = start
                for entries in row:
                    entries[bitset] += a
                    a = a * arrive & width
                start = start * enter & width
    packed = {}
    for c, row in enumerate(data):
        for m, raw in enumerate(row):
            total = raw[0]
            direct = W.pack(raw)
            den = n * (16 * n) ** (c + m + forced) * (2 * B) ** m * factorial(m)
            for h in range(min(c + m + forced, after) + 1):
                fields = tuple((v >> (stride * h)) & mask for v in direct)
                assert sum(fields) == (total >> (stride * h)) & mask
                z = [ceildiv(t * W.LAW, den) for t in fields]
                packed[c, h, m] = (
                    sum(t << (R.FIELD * l) for l, t in enumerate(z)),
                    sum(z),
                )
    return packed


@lru_cache(maxsize=2048)
def core(book, sites, force, hi, lo):
    support = sum(1 << i for i, p in enumerate(sites) if p)
    assert force < 0 or support >> force & 1
    k, _ = limits(book)
    _, _, after = W.sizes(book)
    days = (
        (force,) if force >= 0 else (-1,) + tuple(i for i, p in enumerate(sites) if p)
    )
    table = {d: masks(book, support, d) for d in days}
    active = SMALL if support else 1
    out = []
    for c in range(k):
        rows = R.weights(sites, c, force)[:active]
        for h in range(min(c + (force >= 0) + active, after + 1)):
            start = h - c - (force >= 0)
            total = [0, 0]
            bound = 0
            for m in range(max(start, 0), min(start + hi + 1, active)):
                tag = int(not lo or m - start > lo)
                for d, j, weight in rows[m]:
                    v, w = table[d][c, h, j]
                    total[tag] += weight * v
                    bound += weight * w
            assert 0 <= bound <= R.MASK
            for tag, v in enumerate(total):
                if v:
                    fields = tuple((v >> (R.FIELD * i)) & R.MASK for i in range(16))
                    out.append((c, h, tag, fields))
    return tuple(out)


@lru_cache(maxsize=3072)
def matrix(book, sites, hi, lo, slots, rel, last, force=-1, free=0):
    k, l = limits(book)
    _, _, after = W.sizes(book)
    support = sum(1 << i for i, v in enumerate(sites) if v)
    assert 0 <= min(sites) <= max(sites) < UNIT
    quiet = None if last else (1 << rel if 0 <= rel < 4 else 0)
    fees = tuple(
        tuple(
            s.excluding(x) if i != rel else COST
            for x in range(1 + (k if i < rel else after))
        )
        for i, s in enumerate(slots)
    )
    pairs = {}
    for c, h, tag, raw in core(book, sites, force, hi, lo):
        charge = R.masks(fees, rel, c, h)
        a, b = R.split(raw, charge, quiet, free)
        if a or b:
            scale = RATIO ** max(h - l, 0) * (MASS // R.MASS)
            row = pairs.setdefault((c, min(h, l)), [0] * 6)
            row[tag * 3] += a * scale
            row[tag * 3 + 1] += b * scale
    cap = prod(max(COST, s.fee) for s in slots)
    for c, h, tag, terms in tail(book, support, force, hi, lo):
        p = max(0, max(sites) - U * c)
        extra = sum(n * p**m for m, n in terms)
        if extra:
            row = pairs.setdefault((c, h), [0] * 6)
            row[tag * 3 + 2] += cap * extra
    rows = [[] for _ in range(k + (book != 0))]
    for (c, h), row in pairs.items():
        rows[c].append((h, *row))
    return tuple(tuple(row) for row in rows)


def advance(op, V, f):
    """Propagate all paths and those that exceed a preceding limit."""
    left = V[2 * f % 8]
    right = V.get((2 * f + 1) % 8, left)
    out = []
    for row in op:
        total = over = 0
        for h, a, b, t, x, y, z in row:
            l, lx = left[h]
            r, rx = right[h]
            high = max(l, r)
            new = x * l + y * r + z * high
            total += a * l + b * r + t * high + new
            over += a * lx + b * rx + t * max(lx, rx) + new
        out.append((total, over))
    return tuple(out)


def rounded(rows, den=DEN):
    return tuple((ceildiv(a, den), ceildiv(b, den)) for a, b in rows)


@cache
def terminal(guard):
    k = CENTERS[-1]
    row = W.terminal(guard, True)
    tail = max(ceildiv(v, RATIO**i) for i, v in enumerate(row[k:]))
    return tuple((v, 0) for v in row[:k] + (tail,))


@lru_cache(maxsize=4096)
def first_terms(q, first, triple, coefficient, exit_cap, k, before, blend=J.mix):
    def mix(c):
        return blend(q, coefficient.rate(c, exit_cap), first, triple)

    v = [mix(c) for c in range(k)]
    if k <= before:
        v.append(
            tuple(map(max, zip(*(mix(c) for c in range(k, before + 1)), strict=True)))
        )
    return tuple(v)


def value(u, q, j, triple, e, previous, prices, *, blend=J.mix):
    """Sum paths first admitted by e at one first date and in one branch."""
    first = max(0, next(s for s, x in enumerate(X.basic(u, q)) if x) - j - 1)
    last = 2 if triple else 6
    V = {f: terminal(prices.guard[f >> 2]) for f in (0, 4)}
    Z = {}
    for b in reversed(range(11)):
        book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3
        i = 4 * b
        hi = J.cap(u, b, e)
        lo = J.cap(u, b, previous) if previous else 0
        flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
        rel = min(4, max(-1, j - i))
        local = tuple((l, i + l - j) for l in range(4) if j < i + l <= j + last)
        Y = {}
        next_changes = {}
        for f in flags:
            sites = prices.arrivals[f >> 1][i : i + 4]
            charges = tuple(x[f] for x in prices.slots[i : i + 4])

            block = partial(matrix, book, sites, hi, lo, charges, rel, b >= 9)

            plain = block()
            a = advance(plain, V, f)
            extra = {d: advance(plain, v, f) for d, v in Z.items()}
            for l, d in local:
                extra[d] = advance(block(free=1 << l), V, f)
                if sites[l]:
                    extra[d + 6] = advance(block(force=l), V, f)
            if b == j // 4:
                _, before, _ = W.sizes(book)
                terms = first_terms(
                    q, first, triple, prices.front[f], hi, CENTERS[b], min(before, 28), blend
                )
                extra[0] = a
                row = []
                for c, mix in enumerate(terms):
                    total = over = 0
                    for d, v in extra.items():
                        full, new = v[c]
                        total += full * mix[d]
                        over += new * mix[d]
                    row.append((total, over))
                Y[f] = rounded(row, DEN * W.FRONT)
            else:
                Y[f] = rounded(a)
                for d, v in extra.items():
                    next_changes.setdefault(d, {})[f] = rounded(v)
        V, Z = Y, next_changes
    assert not Z
    initial = W.initial(u, q)[: CENTERS[0]]
    return sum(a * b for a, (_, b) in zip(initial, V[0], strict=True))


def limits_for(q):
    return tuple(e for e in (1, 2, 3, 6, 12) if e < q) + (q,)


def row(u, q, trace=False):
    first = next(s for s, x in enumerate(X.basic(u, q)) if x)
    den = u**q * W.ROUND
    weight = J.weights()[u, q]
    total = 0
    digest = sha256()
    for triple in (True, False):
        previous = 0
        for e in limits_for(q):
            part = 0
            for j in range(max(1, first - 2) if triple else 1, 28):
                rates = P.rates(u, q, e, j, triple, cover_price=price)
                x = value(u, q, j, triple, e, previous, rates)
                digest.update(f"{int(triple)} {e} {j} {x}\n".encode())
                part += x
            total += part
            previous = e
            if trace:
                print(
                    "Part", u, q, int(triple), e, ceil(weight * part / den), flush=True
                )
    probability = W.spill(u, q) + Fraction(total, den)
    return ceil(weight * probability), digest.hexdigest()


def combine(paths):
    rows = {}
    for path in paths:
        for line in path.read_text().splitlines():
            if line.startswith("Fold "):
                _, u, q, ticks, digest = line.split()
                key = int(u), int(q)
                assert key not in rows
                rows[key] = int(ticks), digest
    J.summary(rows)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(16, 32, 64))
    parser.add_argument("--load", type=int, choices=range(4, 29), nargs="+")
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--combine", type=Path, nargs="+")
    args = parser.parse_args()
    if args.combine:
        if args.width or args.load or args.trace:
            parser.error("--combine takes only log paths")
        return combine(args.combine)
    rows = {}
    for q in sorted(set(args.load or range(4, 29))):
        for u in (16, 32, 64):
            if args.width and u != args.width:
                continue
            ticks, digest = row(u, q, args.trace)
            print("Fold", u, q, ticks, digest, flush=True)
            rows[u, q] = ticks, digest
    if len(rows) == 75:
        J.summary(rows)
    else:
        print("Selected µG", Fraction(sum(v[0] for v in rows.values()), 1 << 20))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    run()
