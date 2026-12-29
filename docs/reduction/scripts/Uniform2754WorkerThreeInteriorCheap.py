"""Replay the three per-band certificates and export verified tick inputs.

Use Python 3.11 or newer. The note gives the parallel replay, the
two guard tests and the distinction between old and new tick sums.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import sha256
from math import ceil, comb, factorial
from pathlib import Path
import re
import sys
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))

import Uniform2752InteriorBandTicks as T

F = T.F
W = F.W
R = F.R
U = F.U
QBITS, STEP, WIDTH = 80, 12, 192
BASE = 1 << STEP
DIGIT = (1 << WIDTH) - 1
DEN = 1 << QBITS
assert U == 32 and W.ROUND == 1 << 200 and F.RATIO == 16


class Profile(NamedTuple):
    bits: int
    private: bool
    ticks: int


PROFILES = {
    "binary": Profile(15, False, 2278702757),
    "affine": Profile(20, False, 2224525675),
    "private": Profile(20, True, 2219924702),
}


@cache
def guard_counts(require_private):
    """Count ordered lists with strict growth or the stronger private-bit test."""
    words = W.CH
    source = words.alphabet()
    bits = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", source, re.M)[1], 16)
    ranks = Counter()
    for _ in range(255):
        bits, w = divmod(bits, 65536)
        ranks[w % 16, w // 16 % 16, w // 256] += 1
    assert bits == 0
    center = list(words.columns(0, ranks))
    outside = [a for s in (512, 513, 1024, 1025, 1536, 1537) for a in words.columns(s, ranks)]
    counts = [[0] * 5 for _ in range(13)]
    for target, mult in center:
        def hist(columns):
            out = Counter()
            for word, weight in columns:
                out[words.mask(word, target)] += weight
            return out

        inside, other = hist(center), hist(outside)
        assert sum(inside.values()) == 1020 and sum(other.values()) == 6120

        # A bit private to an earlier label can only disappear.
        # Keep the set of its remaining private bits until the last step.
        def visit(union, private, weight, result):
            if union == 15:
                result[len(private)] += weight
                return
            for mask, w in other.items():
                new = mask & ~union
                if new and (not require_private or all(v & ~mask for v in private)):
                    updated = tuple(bits & ~mask for bits in private) + (new,)
                    visit(union | mask, updated, weight * w, result)

        finish = [[0] * 5 for _ in range(16)]
        for start, target_row in enumerate(finish):
            visit(start, (), 1, target_row)
        row = [1] + [0] * 15
        for c in range(13):
            for h in range(5):
                counts[c][h] += mult * sum(v * finish[i][h] for i, v in enumerate(row))
            row = words.extend(row, inside)
    return counts


@cache
def terminal(g, private):
    assert 18 <= g <= 174
    values = []
    for c, row in enumerate(guard_counts(private)):
        price = sum(Fraction(n * g**h, 1020**(1+c+h) * factorial(h) * 2048**h)
                    for h, n in enumerate(row))
        values.append(ceil(price * W.ROUND))
    high = max(F.ceildiv(v, 16**j) for j, v in enumerate(values[4:]))
    return tuple((v, 0) for v in values[:4] + [high])


class Shape(NamedTuple):
    book: int
    support: int
    force: int
    high: int
    low: int
    a: int
    tags: int

    @property
    def size(self):
        k, l = F.limits(self.book)
        return k + int(self.book != 0), l + 1, self.tags

    @property
    def length(self):
        k, n, t = self.size
        return k * n * t

    def index(self, c, h, tag):
        k, n, t = self.size
        assert 0 <= c < k and 0 <= h < n and tag in (0, 1)
        return (c * t + (tag if t == 2 else 0)) * n + h


def shapes(book, sites, force, hi, lo):
    k, _ = F.limits(book)
    support = sum(1 << d for d, v in enumerate(sites) if v)
    assert force < 0 or support >> force & 1
    floor = min((v // U for v in sites if v), default=0)
    a = min(k - 1 + 4 + int(force >= 0), floor) if support else k - 1
    tags = 1 + int(0 < lo < hi)
    core = Shape(book, support, force, min(hi, a), min(lo, a), a, tags)
    tail = Shape(book, support, force, hi, lo, min(max(sites) // U, k), tags)
    return core, tail


def falling(scale, base, start, stop):
    """Coefficients of scale times the translated falling product."""
    poly = [scale]
    for i in range(start, stop):
        x = (base - i) * U
        assert x >= 0
        poly = [v*x + w for v, w in zip(poly + [0], [0] + poly, strict=True)]
    return poly


@cache
def ones(n):
    return ((1 << (WIDTH * n)) - 1) // DIGIT


@cache
def low(n, w):
    return ones(n) * ((1 << w) - 1)


def shrink(x, n, w):
    """Take a ceiling by 2**w in every digit. The margin is checked at setup."""
    assert 0 < w < WIDTH
    return ((x + low(n, w)) >> w) & low(n, WIDTH - w)


def rounded_column(terms, degree, den):
    word = total = 0
    for i, x in terms.items():
        v = F.ceildiv(x << (QBITS + STEP * degree), den)
        word += v << (WIDTH * i)
        total += v
    return word, total


@lru_cache(maxsize=256)
def core_table(key):
    """Pack all masks, two responses to the exit test and both counts."""
    book, support, force, hi, lo, a, _ = key
    k, l = F.limits(book)
    n = key.length
    need = int(force >= 0)
    acc = defaultdict(Counter)
    for c in range(k):
        for m in range(5 if support else 1):
            if c + m + need > a:
                continue
            if need:
                poly = falling(R.DEN // U**m, a-c, 0, m)
                terms = [(force, m)]
            elif m:
                poly = falling((R.ORDER // m) * U**(R.ARRIVALS-m), a-c, 1, m)
                terms = [(d, m-1) for d in range(4) if support >> d & 1]
            else:
                poly = [R.DEN]
                terms = [(-1, 0)]
            for h in range(min(c + m + need, W.sizes(book)[2]) + 1):
                exits = c + m + need - h
                if exits > hi:
                    continue
                idx = key.index(c, min(h, l), int(not lo or exits > lo))
                ratio = 16**max(0, h-l)
                for day, order in terms:
                    word, _ = F.masks(book, support, day)[c, h, order]
                    for mask in range(16):
                        field = (word >> (mask * R.FIELD)) & R.MASK
                        if not field:
                            continue
                        for r, v in enumerate(poly):
                            z = field * v * ratio
                            if m and not need:
                                acc[day, r][idx + n * mask] += z
                                z *= U * (a-c)
                            acc[-1, r][idx + n * mask] += z
    bound = 16 * n
    packed = []
    for (day, r), terms in sorted(acc.items()):
        word, s = rounded_column(terms, r + int(day >= 0), R.MASS)
        bound += s
        packed.append((day, r, word))
    assert bound < 1 << 85
    return tuple(packed)


@lru_cache(maxsize=512)
def core_fast(key, sites):
    x = max(sites) - key.a * U if key.support else 0
    assert 0 <= x < BASE
    assert all(not v or key.a * U <= v < BASE for v in sites)
    power = (1, x, x*x, x*x*x, x*x*x*x)
    z = 0
    for d, r, word in core_table(key):
        degree = r + int(d >= 0)
        coeff = power[r] if d < 0 else (sites[d] - key.a * U) * power[r]
        z += word * (coeff << (STEP * (4 - degree)))
    return shrink(z, 16 * key.length, STEP * 4)


@lru_cache(maxsize=1024)
def tail_table(key):
    book, support, force, hi, lo, a, _ = key
    acc = [Counter() for _ in range(15)]
    for c, h, tag, terms in F.tail(book, support, force, hi, lo):
        idx = key.index(c, h, tag)
        for m, amount in terms:
            if c > a and m:
                continue
            for r in range(m + 1):
                acc[r][idx] += amount * comb(m, r) * ((a-c) * U)**(m-r)
    table = []
    bound = 3 * key.length
    for r, terms in enumerate(acc):
        word, s = rounded_column(terms, r, F.MASS)
        bound += s
        table.append(word)
    assert bound < 1 << 81
    return tuple(table)


@lru_cache(maxsize=4096)
def tail_fast(key, p):
    x = p - key.a * U
    assert 0 <= x < BASE
    tab = tail_table(key)
    if not any(tab):
        return 0
    coeffs = [x**i << (STEP * (5-i)) for i in range(6)]
    z = 0
    for base in (10, 5, 0):
        v = z * coeffs[5]
        for i in range(5):
            if tab[base+i]:
                v += tab[base+i] * coeffs[i]
        z = shrink(v, key.length, STEP * 5)
    return z


@cache
def count_masks(k, n, t, before, i, limit):
    """Bit planes of the number of excluded labels in each response field."""
    m = k * n * t
    counts = [min(limit, a // (n*t) if before else a % n) for a in range(m)]
    repeat = DIGIT * (ones(m * (1 << i)) // ones(m))
    return tuple(repeat * sum(((v >> b) & 1) << (WIDTH*a) for a, v in enumerate(counts))
                 for b in range(max(counts).bit_length()))


def fees(slot, bits):
    """Upper intercept and lower slope of the one-site deduction."""
    H = 1 << bits
    base = F.ceildiv(slot.fee * H, F.COST)
    if not slot.maximum:
        assert base == 0
        return 0, 0, 0
    if bits == 15:
        slope = base - F.ceildiv(slot.excluding(1) * H, F.COST)
        limit = 1
    else:
        assert bits == 20
        slope = (slot.fee * H * U) // (F.COST * slot.maximum)
        limit = min(7, slot.maximum // U)
    assert 0 <= slope * limit <= base <= H
    return base, slope, limit


def split_fast(key, raw, slots, rel, last, free, bits):
    k, n, t = key.size
    m = key.length
    req = 1 << rel if 0 <= rel < 4 else 0
    assert req & free == 0
    z = raw
    for i in range(3, -1, -1):
        half = WIDTH * m * (1 << i)
        high = z >> half
        lower = z & ((1 << half) - 1)
        if req == 1 << i:
            z = high << bits
        elif free == 1 << i:
            z = (high + lower) << bits
        else:
            base, slope, limit = fees(slots[i], bits)
            z = (lower << bits) + high * base
            if slope and limit:
                planes = count_masks(k, n, t, i < rel, i, limit)
                z -= slope * sum((high & mask) << bit for bit, mask in enumerate(planes))
    if last:
        return shrink(z, m, 4*bits), 0
    quiet = (raw >> (req * WIDTH * m)) & ((1 << (WIDTH * m)) - 1)
    return quiet, shrink(z - (quiet << (4*bits)), m, 4*bits)


class Packed(NamedTuple):
    shape: tuple
    marked: bool
    clear: int
    setbit: int
    tail: int


@lru_cache(maxsize=2048)
def matrix(book, sites, hi, lo, slots, rel, last, bits, force=-1, free=0):
    assert all(0 <= s.fee <= F.COST for s in slots)
    core, tail = shapes(book, sites, force, hi, lo)
    raw = core_fast(core, sites)
    left, right = split_fast(core, raw, slots, rel, last, free, bits)
    extra = tail_fast(tail, max(sites))
    return Packed(core.size, not lo, left, right, extra)


@cache
def shifts(k, n):
    """Insert a gap of n digits after every 2n-digit row."""
    out = []
    step = 1 << ((k-1).bit_length() - 1) if k > 1 else 0
    while step:
        mask = 0
        for j in range(0, k, 2 * step):
            mask |= ((1 << (min(step, k-j) * 2*n*WIDTH)) - 1) << (j * 3*n*WIDTH)
        out.append((mask, step * n * WIDTH))
        step //= 2
    return tuple(out)


def operand(word, k, n, t):
    if t == 2:
        for mask, shift in shifts(k, n):
            lower = word & mask
            word = lower | ((word ^ lower) << shift)
    return word


def rhs(vec, n, t, shift):
    """Reverse h, taking both upward-rounded child mantissas in the same units."""
    assert len(vec) == n
    v = sum((-(-a >> shift)) << (WIDTH*i) for i, (a, _) in enumerate(reversed(vec)))
    if t == 1:
        return v
    e = sum((-(-b >> shift)) << (WIDTH*i) for i, (_, b) in enumerate(reversed(vec)))
    w = n * WIDTH
    return v + (v << w) + (e << (2*w))


def advance(op, values, f):
    left = values[2*f % 8]
    right = values.get((2*f + 1) % 8, left)
    k, n, t = op.shape
    high = tuple((max(a, c), max(b, d)) for (a, b), (c, d) in zip(left, right, strict=True))
    assert all(0 <= e <= v for vec in (left, right) for v, e in vec)
    if t == 1 and not op.marked:
        assert all(e == 0 for _, e in high)
    shift = max(0, max(v for v, _ in high).bit_length() - 87)
    arrays = {}
    for word, vec in ((op.clear, left), (op.setbit, right), (op.tail, high)):
        if word:
            arrays[vec] = arrays.get(vec, 0) + word
    z = sum(operand(w, k, n, t) * rhs(vec, n, t, shift) for vec, w in arrays.items())
    out = []
    for c in range(k):
        offset = ((c+1)*n - 1 if t == 1 else (3*c+2)*n - 1) * WIDTH
        a = (z >> offset) & DIGIT
        b = (a if op.marked else 0) if t == 1 else (z >> (offset + WIDTH*n)) & DIGIT
        assert b <= a
        out.append((a << shift, b << shift))
    return tuple(out)


@cache
def blend(q, r, first, triple):
    assert 0 <= r <= 2*q + 4
    if triple:
        return F.J.mix(q, r, first, True)
    row = T.grid.table(q, False, False)[r][min(first, 2)]
    base, free, forced = W.mix(0, row)
    return (base,) + tuple(free[d] for d in range(1, 7)) + tuple(forced[d] for d in range(1, 7))


def value(u, q, j, triple, e, previous, prices, profile, *, step=advance):
    """Use the selected limits, the same state addresses and a shorter row computation."""
    first = max(0, next(s for s, x in enumerate(F.X.basic(u, q)) if x) - j - 1)
    length = 2 if triple else 6
    values = {f: terminal(prices.guard[f >> 2], profile.private) for f in (0, 4)}
    pending = {}
    for b in reversed(range(11)):
        book = min(2, b) if b < 8 else 3
        i = 4*b
        hi = F.J.cap(u, b, e)
        lo = F.J.cap(u, b, previous) if previous else 0
        flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
        rel = min(4, max(-1, j-i))
        local = [(l, i+l-j) for l in range(4) if j < i+l <= j+length]
        plain, changes = {}, {}
        for f in flags:
            sites = prices.arrivals[f >> 1][i:i+4]
            assert all(not x or q*U <= x < BASE for x in sites)
            slots = tuple(x[f] for x in prices.slots[i:i+4])
            args = (book, sites, hi, lo, slots, rel, b >= 9, profile.bits)
            block = matrix(*args)
            raw = step(block, values, f)
            extra = {d: step(block, v, f) for d, v in pending.items()}
            for l, d in local:
                extra[d] = step(matrix(*args, free=1 << l), values, f)
                if sites[l]:
                    extra[d+6] = step(matrix(*args, force=l), values, f)
            if b != j // 4:
                plain[f] = F.rounded(raw, DEN)
                for d, v in extra.items():
                    changes.setdefault(d, {})[f] = F.rounded(v, DEN)
                continue
            before = min(W.sizes(book)[1], 28)
            weights = F.first_terms(q, first, triple, prices.front[f], hi, F.CENTERS[b], before, blend)
            extra[0] = raw
            row = []
            for c, mix in enumerate(weights):
                a = sum(v[c][0] * mix[d] for d, v in extra.items())
                z = sum(v[c][1] * mix[d] for d, v in extra.items())
                row.append((a, z))
            plain[f] = F.rounded(row, DEN * W.FRONT)
        values, pending = plain, changes
    assert not pending
    initial = W.initial(u, q)[:29]
    return sum(a * b for a, (_, b) in zip(initial, values[0], strict=True))


class Band(NamedTuple):
    i: int
    e: int
    previous: int
    u: int
    q: int
    j: int
    triple: bool
    x: int | None
    ticks: int | None

    def price(self, v):
        return ceil(F.J.weights()[self.u, self.q] * v / (self.u**self.q * W.ROUND))

    def compute(self, profile, *, step=advance):
        prices = F.P.rates(self.u, self.q, self.e, self.j, self.triple, cover_price=F.price)
        y = value(self.u, self.q, self.j, self.triple, self.e, self.previous, prices, profile, step=step)
        assert y >= 0 and (self.x is None or y <= self.x), (self, y)
        return y


def reference():
    """Check the original Lean manifest, then read xOf and tOf by key."""
    files = (HERE / "Uniform2752InteriorBandTicks.sha256").read_text().splitlines()
    expected = {"Plan", "Ticks"} | {f"Ticks_q{q}" for q in range(4, 29)}
    expected = {f"src/{T.PREFIX}{s}.lean" for s in expected}
    for line in files:
        digest, name = line.split()
        assert name in expected
        expected.remove(name)
        assert sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    assert not expected
    refs = {}
    for q in range(4, 29):
        src = (ROOT / f"src/{T.PREFIX}Ticks_q{q}.lean").read_text()
        for k, index, body in re.findall(r"def bands_(\d)_(\d+) : List TickRow := \[(.*?)\]", src, re.S):
            assert int(index) == q
            for t, e, j, x, n in re.findall(r"\((true|false), (\w+), (\w+), (\w+), (\w+)\)", body):
                key = (16 << int(k), q, int(j, 0), t == "true", int(e, 0))
                assert key not in refs
                refs[key] = int(x, 0), int(n, 0)
    return refs


def selected(compare=True):
    """The generator needs the fixed plan, even when replacing the original rows."""
    refs = reference() if compare else {}
    plan = T.load(ROOT / f"src/{T.PREFIX}Plan.lean")
    assert len(plan) == 3825
    out = {}
    for i, ((u, q, j, t), menu) in enumerate(plan):
        p = 0
        for e in T.frozen.caps(q, menu):
            x, n = refs.pop((u, q, j, bool(t), e)) if compare else (None, None)
            case = Band(i, e, p, u, q, j, bool(t), x, n)
            assert p < e <= q and (not compare or case.price(x) == n)
            out[i, e] = case
            p = e
        assert p == q
    assert not refs and len(out) == 9704
    return out


def verify_parts(profile, parts, work):
    """Check all four hashes before writing anything. Never replace a different file."""
    manifest = Path(__file__).with_suffix(".sha256")
    hashes = {}
    for line in manifest.read_text(encoding="ascii").splitlines():
        digest, name = line.split()
        assert name not in hashes
        hashes[name] = digest
    assert hashes.keys() == {f"{p}/part{i}" for p in PROFILES for i in range(4)}
    for i, part in enumerate(parts):
        name = f"{profile}/part{i}"
        assert sha256(part).hexdigest() == hashes[name], name
    if work is not None:
        dest = work / profile
        dest.mkdir(exist_ok=True, parents=True)
        for i, part in enumerate(parts):
            path = dest / f"part{i}"
            if path.exists():
                assert path.read_bytes() == part, f"Conflicting input {path}"
            else:
                with path.open("xb") as out:
                    out.write(part)


def report(args, bands, answers):
    assert bands.keys() == answers.keys()
    digest = sha256()
    parts = [bytearray() for _ in range(4)]
    total = ref = zero = 0
    worst = Fraction(0)
    for (i, e), c in bands.items():
        y = answers[i, e]
        assert y >= 0
        if not args.no_reference:
            assert y <= c.x, (c, y)
            if c.x:
                worst = max(worst, Fraction(y, c.x))
            else:
                zero += 1
            ref += c.ticks
        ticks = c.price(y)
        total += ticks
        digest.update(f"{i} {e} {y}\n".encode("ascii"))
        parts[i % 4].extend(f"{i} {e} {y} {ticks}\n".encode("ascii"))
    spill = sum(ceil(w * W.spill(u, q)) for (u, q), w in F.J.weights().items())
    assert spill == 3752528 and total + spill == PROFILES[args.profile].ticks
    if not args.no_reference:
        assert ref == 2526828315 and zero == 9
    verify_parts(args.profile, parts, args.work)
    print("Profile", args.profile, "bands", len(bands))
    if args.no_reference:
        print("Original ceilings not checked")
    else:
        print("Original", ref + spill, "zero ceilings", zero, "upper ratio ppm", ceil(worst * 10**6))
    print("Nonspill", total, "spill", spill, "repriced", total + spill)
    print("Digest", digest.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=PROFILES, default="binary")
    parser.add_argument("--work", type=Path, help="write verified <profile>/part0 through part3")
    parser.add_argument("--no-reference", action="store_true",
                        help="regenerate from the plan without reading the original Lean tick rows")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--shard", type=int, choices=range(4))
    modes.add_argument("--combine", type=Path, nargs="+")
    modes.add_argument("--group", type=int, metavar="INDEX")
    args = parser.parse_args()
    partial = args.shard is not None or args.group is not None
    if partial and args.work is not None:
        parser.error("--work needs all cases, either directly or via --combine")
    if args.group is not None and not 0 <= args.group < 3825:
        parser.error("--group must be in 0..3824")
    bands = selected(not args.no_reference)
    answers = {}
    if args.combine:
        for path in args.combine:
            for line in path.read_text().splitlines():
                i, e, y = map(int, line.split())
                assert (i, e) in bands and (i, e) not in answers
                answers[i, e] = y
    else:
        for (i, e), case in bands.items():
            if args.shard is not None and T.frozen.LOADS.index(case.q) % 4 != args.shard:
                continue
            if args.group is not None and i != args.group:
                continue
            y = case.compute(PROFILES[args.profile])
            if partial:
                print(i, e, y, flush=True)
            else:
                answers[i, e] = y
        if partial:
            return
    report(args, bands, answers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
