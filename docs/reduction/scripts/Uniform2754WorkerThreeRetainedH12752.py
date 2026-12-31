"""Audit the retained large-load comparisons and the extra sweep endpoint at four.

Read only the public schedules. With --lean-src, also check the supplied directory
of Lean sources against the price columns used for the comparisons.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial, floor, prod
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early
import Uniform2754WorkerThreeEarlyCheck as forward
import Uniform2754WorkerThreeEarlyWords as words
import Uniform2754WorkerThreeLarge as large


Q = 2048
WIDTHS = (16, 32, 64)
SWEEP = "57ab3d45e212d7f0d4685a8db160718898349923fb0e04cbb800023458b490d6"
ORIGINAL = "0a944ad2507dbcb03ff20e4d3a71289f9d8156eec919fd56d2c55a37962ecf29"
JOINT = "99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a"
LABELS = "f7eae39c6c3c10473ff8d3d6f143600ae3a8ea93353756c679bf6b27c37b9a06"


def take(src, stem, start, end, sizes):
    text = (src / ("Uniform2752Large" + stem + ".lean")).read_text()
    part = text.split(start, 1)[1].split(end, 1)[0]
    rows = [list(map(int, row.split(","))) for row in re.findall(r"\[([0-9,\s]+)\]", part)]
    assert list(map(len, rows)) == sizes
    return rows


def line(*fields):
    return (" ".join(map(str, fields)) + "\n").encode("ascii")


def report(name, gaps):
    key = min(gaps, key=gaps.get)
    assert gaps[key] > 0
    print(name, "rows", len(gaps), "closest", *key,
          "gap in trillionths", floor(gaps[key] * 10**12), flush=True)


@cache
def row_weights():
    """Cancel powers of two in 2^20 10^6 npos common unitCap."""
    text = early.data("Alias29Pooled.lean")
    base = F(10**6 * 39 * 135 * 255**15 * (2**62 // 255**6) * 4002,
             2**210 * 29 * 2826571050756)
    out = {}
    for k, upper in enumerate((69, 73, 74)):
        pool = re.search(rf"if k = {k} then \[([0-9, ]+)\]", text)
        bank = list(map(int, pool[1].split(",")))
        factor = (299520, 105984, 3200)[k] * (745, 820, 828)[k]
        for q in range(29, upper):
            out[16 << k, q] = base * factor * bank[q]
    assert out == early.weights()
    return out


@cache
def guard_counts():
    """Count complete column unions by excluding sets of missed tests."""
    data = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", words.alphabet(), re.M)[1], 16)
    ranks = Counter()
    for _ in range(255):
        data, w = divmod(data, 65536)
        ranks[w & 15, (w >> 4) & 15, w >> 8] += 1
    assert data == 0
    center = list(words.columns(0, ranks))
    offsets = {x for x in range(1, 2049) if any((4*x+b) % 2049 < 4 for b in range(4))}
    assert offsets == {d % 2049 for d in (-1024, -513, -512, 512, 513, 1024)}
    outside = [z for s in offsets for z in words.columns(s, ranks)]
    totals = [[0] * 5 for _ in range(13)]
    for target, mult in center:
        def avoiding(group):
            hist = Counter()
            for word, weight in group:
                hist[words.mask(word, target)] += weight
            return [sum(n for v, n in hist.items() if not (v & s)) for s in range(16)]

        inside, other = avoiding(center), avoiding(outside)
        assert inside[0] == 1020 and other[0] == 6120
        for s in range(16):
            sign = (-1)**s.bit_count()
            for c, row in enumerate(totals):
                x = sign * mult * inside[s]**c
                for d in range(5):
                    row[d] += x * other[s]**d
    assert totals == words.union_counts()
    return totals


def donor_graph(guard):
    """Compare every compressed path with the direct tuple of residue columns."""
    rates = early.rates
    initial, layers = rates.graph(guard)
    residues = range(512, 2049) if guard else range(1024, 1537)
    assert rates.WEIGHTS == tuple(2**i for i in range(8))

    @cache
    def columns(n):
        forms = [[0] * 8 for _ in range(2049)]
        for age in range(8):
            lag = n - age - 2
            if not 1 <= lag <= 10:
                continue
            for site in range((1 << age) + 1):
                index = 7 - age + int(0 < site < (1 << age))
                start = (2*site - 1) << (lag-1)
                for bit in range(1 << lag):
                    forms[(start + bit) % 2049][index] += (1 << (11-lag)) - 1
        rows = tuple(map(tuple, forms))
        assert rows == rates.columns(n)
        return rows

    if guard:
        f = columns(9)
        paths = [(pair,) for pair in initial]
        direct = [((f[z], f[(z-384) % 2049]),) for z in residues]
        assert set(direct) == set(paths)
    else:
        paths, direct = [()], [() for _ in residues]
    total = 0
    assert [n for n, _, _ in layers] == list(range(10, 20))
    for n, forms, edges in layers:
        assert set(forms) == set(columns(n))
        paths = [paths[i] + (forms[j],) for i, j in edges]
        candidates = set()
        for b in range(1 << (n-9)):
            # Use the same target suffix at all lags, retaining its low bits.
            shifts = []
            for lag in range(10, n+1):
                code = b % (1 << (lag-9))
                offset = 3 << (lag-2) if code < 1 << (lag-10) else 0
                shifts.append((columns(lag), 512*code - offset))
            for z, start in zip(residues, direct, strict=True):
                candidates.add(start + tuple(row[(z+s) % 2049] for row, s in shifts))
        assert candidates == set(paths) and len(paths) == len(candidates)
        total += len(residues) << (n-9)
    return total


OLD = (1, 2, 3, 5, 8, 13, 20, 29)
NEW = (1, 2, 3, 4, 5, 8, 13, 20, 29)
LENGTHS = [23, 27, 28]


def spill(u, q, first, second):
    return (F(comb(q, first), u**first) + F(comb(q, second), (16*u)**second)
            + F(10*comb(q, 13), Q**13) + F(11*comb(q, 15), 1024**15))


@cache
def intersections(book):
    """Enumerate a helper word and its first mismatch relative to the target."""
    letters = words.words(book)
    out = [Counter() for _ in range(16)]
    for target, mass in letters.items():
        below = Counter()
        for helper, count in letters.items():
            mask = sum((x < y) << i for i, (x, y) in enumerate(zip(helper, target)))
            below[mask] += count
        strict = [sum(n for v, n in below.items() if v & s == s) for s in range(16)]
        for s in range(16):
            profiles = []
            for start in range(5):
                exits = 0
                needed = 0
                for d in range(start, 4):
                    if s & (1 << d):
                        needed |= 1 << d
                    else:
                        exits += strict[needed] << (3 - d + start)
                profiles.append((exits, strict[needed] << start))
            out[s][tuple(profiles)] += mass
    assert out == words.profiles(book)
    return out


@cache
def rank_rows(book, support):
    """Powers at 2^512 encode the survivor count. Invert on individual digits."""
    n = words.BOOKS[book][1]
    D = 16 * n
    before, after = (29, 15, 12, 12)[book], (15 if book == 0 else 12)
    order = 14 if support else 0
    assert n * D**before * (4*D)**order < 1 << 512
    limit = (1 << (512*(after+1))) - 1
    totals = [[[] for _ in range(order+1)] for _ in range(before+1)]
    for group in intersections(book):
        types = Counter()
        for profile, count in group.items():
            factors = [x + (y << 512) for x, y in profile]
            new = sum(factors[i+1] for i in range(4) if support & (1 << i))
            types[factors[0], new] += count
        cells = [[0] * (order+1) for _ in totals]
        for (old, new), count in types.items():
            arrivals = [pow(new, m, limit + 1) for m in range(order+1)]
            for c, row in enumerate(cells):
                a = count * pow(old, c, limit + 1)
                for m, z in enumerate(arrivals):
                    row[m] += a * z & limit
        for c, row in enumerate(cells):
            for m, z in enumerate(row):
                totals[c][m].append(z)
    den = n * D**before * (2*Q*D)**order * factorial(order)
    out = []
    for c, by_count in enumerate(totals):
        by_end = [[] for _ in range(after+1)]
        for m, packed in enumerate(by_count):
            unit = D**(before-c) * (2*Q*D)**(order-m) * (factorial(order)//factorial(m))
            for h in range(after+1):
                exact = [(x >> (512*h)) % (1 << 512) for x in packed]
                mass = exact[0]
                for i in range(15, -1, -1):
                    exact[i] -= sum(exact[t] for t in range(i+1, 16) if i & t == i)
                assert min(exact) >= 0 and sum(exact) == mass
                if mass:
                    assert c + m >= h
                    by_end[h].append((c + m - h, m, [unit*x for x in exact]))
        out.append(by_end)
    return den, out


@cache
def kernels(book, support, rate, cap):
    den, rows = rank_rows(book, support)
    powers = [rate**m for m in range(15)]
    result = []
    for c, row in enumerate(rows):
        for h, terms in enumerate(row):
            weights = [0] * 16
            for exits, m, coeff in terms:
                if exits <= cap:
                    for mask, x in enumerate(coeff):
                        weights[mask] += x * powers[m]
            if any(weights):
                result.append((c, h, weights))
    return den, result


def block(u, b, limit, rates, rho, bits):
    start = 4*b
    book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3
    hits = rates[start:start+4]
    support = sum((x > 0) << i for i, x in enumerate(hits))
    cap = limit + 2*int(b == 0 and u == 16) if b < 9 else 29
    den, entries = kernels(book, support, max(hits), cap)
    costs = [-(-x // (1 << (112-bits))) for x in rho[start:start+4]]
    factors = [prod(costs[i] if m & (1 << i) else 1 << bits for i in range(4))
               for m in range(16)]
    cells = {(c, h): sum(x*y for x, y in zip(weights, factors, strict=True))
             for c, h, weights in entries}
    return den << (4*bits), cells


def grid_value(initial, terminal, layers, bits, upper):
    sign = 1 if upper else -1
    v = [sign * ceil(sign * x * (1 << bits)) for x in terminal]
    for den, entries in reversed(layers):
        out = [0] * len(initial)
        for (c, h), z in entries.items():
            out[c] += v[h] * z
        v = [-sign * ((-sign * x) // den) for x in out]
    return F(sum(x*y for x, y in zip(initial, v, strict=True)), 1 << bits)


def crossed(initial, terminal, top, common):
    """No step rounding. The first interval starts with all its mass paid."""
    waiting, paid = initial, [0] * len(initial)
    if not common:
        waiting, paid = paid, waiting
    divisor = 1
    for b, (den, entries) in enumerate(top):
        divisor *= den
        lower = common[b][1] if common else {}
        if common:
            assert den == common[b][0] and lower.keys() <= entries.keys()
        left, right = [0] * 16, [0] * 16
        for key, x in entries.items():
            c, h = key
            y = lower.get(key, 0)
            assert 0 <= y <= x
            left[h] += waiting[c] * y
            right[h] += paid[c] * x + waiting[c] * (x-y)
        waiting, paid = left, right
    assert not any(paid[len(terminal):])
    return sum((x*y for x, y in zip(paid, terminal)), F()) / divisor


def rounded_cells(initial, terminal, top, common):
    """Round positive common and newly crossing cells independently."""
    scale = 1 << 36
    paid = [ceil(x * (1 << 96)) for x in terminal]
    waiting = [0] * len(terminal)
    for b in reversed(range(len(top))):
        den, entries = top[b]
        lower = common[b][1] if common else {}
        new_waiting, new_paid = [0] * len(initial), [0] * len(initial)
        for key, x in entries.items():
            c, h = key
            y = lower.get(key, 0)
            # Both masses are exact. Never difference two rounded cells.
            keep = -(-(y * scale) // den)
            hit = -(-((x-y) * scale) // den)
            assert 0 <= keep and 0 <= hit and keep + hit < 1 << 62
            new_waiting[c] += keep * waiting[h] + hit * paid[h]
            new_paid[c] += (keep + hit) * paid[h]
        waiting = [-(-x // scale) for x in new_waiting]
        paid = [-(-x // scale) for x in new_paid]
    result = waiting if common else paid
    return F(sum(x*y for x, y in zip(initial, result, strict=True)), 1 << 96)


def sweep_bracket(u, q, p, e, bits, grid):
    initial = [comb(q, c) * (u-1)**(q-c) for c in range(30)]
    rates, _, guard, rho = early.rates.prices(u, q, e)
    terminal = words.guardend(guard)
    assert early.rates.S == 1 << 112 and len(rho) == 44

    def matrices(bound):
        return [block(u, b, bound, rates, rho, bits) for b in range(11)]

    top, common = matrices(e), matrices(p) if p else []
    exact = crossed(initial, terminal, top, common)
    limits = []
    for up in (False, True):
        raw = grid_value(initial, terminal, top, grid, up)
        if p:
            raw -= grid_value(initial, terminal, common, grid, not up)
        limits.append(raw)
    assert max(0, limits[0]) <= exact <= limits[1]
    values = [limits[0], exact, limits[1]]
    if bits == 16:
        upper = rounded_cells(initial, terminal, top, common)
        assert exact <= upper
        values.append(upper)
    return tuple(x / u**q for x in values)


def sweep_row(u, q):
    @cache
    def term(p, e, bits, grid):
        return sweep_bracket(u, q, p, e, bits, grid)

    def evaluate(seq, bits, grid):
        terms = [term(p, e, bits, grid) for p, e in zip((0,) + seq, seq)]
        return tuple(map(sum, zip(*terms, strict=True)))

    old = evaluate(OLD, 112, 176)
    new = evaluate(NEW, 112, 176)
    small = evaluate(NEW, 16, 96)
    kernels.cache_clear()
    return old, new, small


def sweep(src):
    assert donor_graph(False) == 1049598 and donor_graph(True) == 3144702
    guard_counts()
    if src:
        caps = take(src, "PortTotals", "def sweepTicks ", "if q < 46", LENGTHS)
        nums = take(src, "SweepBudget", "def sweepNumerators ", "def sweepBound", LENGTHS)
    weights = row_weights()
    goals = {(u, q) for u, n in zip(WIDTHS, LENGTHS, strict=True) for q in range(46, 46+n)}
    assert goals == {x for x in weights if x[1] >= 46}
    old_gaps, new_gaps, coarse, relative, savings = {}, {}, {}, {}, {}
    dyadic = {}
    same, updated, compact, cells = Counter(), Counter(), Counter(), Counter()
    digest = sha256()
    for u, q in sorted(goals):
        w = weights[u, q]
        spill_price = spill(u, q, 30, 16)
        old, new, small = sweep_row(u, q)
        numerator = old[2] * (u**q << 176)
        assert numerator.denominator == 1
        before, after, simpler = [w * (spill_price + x[2]) for x in (old, new, small)]
        cap = ceil(before)
        if src:
            k = WIDTHS.index(u)
            assert numerator == nums[k][q-46] and cap == caps[k][q-46]
        assert 1000 * max(new[2], small[2], small[3]) < 999 * old[2]
        assert new[1] <= small[1]
        assert ceil(w * (spill_price + old[1])) == cap
        old_gaps[u, q], new_gaps[u, q] = cap - before, cap - after
        relative[u, q] = (cap - after) / cap
        savings[u, q] = 1 - new[2] / old[2]
        coarse[u, q] = 1 - small[2] / old[2]
        dyadic[u, q] = 1 - small[3] / old[2]
        cells[u] += ceil(w * (spill_price + small[3]))
        same[u] += cap
        updated[u] += ceil(after)
        compact[u] += ceil(simpler)
        digest.update(line(u, q, cap, numerator.numerator))
        if (u, q) in ((16, 48), (32, 47)):
            assert w * (old[2] - old[0]) < F(1, 10**22)
            print("Tight", u, q, cap, "trillionths before and after",
                  floor((cap-before) * 10**12), floor((cap-after) * 10**12), flush=True)
    assert list(same.values()) == [1199707, 4037459, 47150]
    assert list(updated.values()) == [1157235, 3791670, 46384]
    assert sum(compact.values()) == 4997712 and sum(cells.values()) == 5000640
    assert digest.hexdigest() == SWEEP
    print("Sweep totals", sum(same.values()), sum(updated.values()),
          sum(compact.values()), sum(cells.values()))
    report("Original", old_gaps)
    report("With four", new_gaps)
    report("Fraction of cap", relative)
    report("Fraction of original retained bound", savings)
    report("Fraction of original retained bound at shifts 16 and 96", coarse)
    report("Fraction of original retained bound at shifts 16, 36 and 96", dyadic)


FIRST = (1, 2, 3, 5, 8, 13, 20, 33)
SPLIT = (1, 2, 3, 4, 5, 8, 13, 20, 33)
SPECIAL = (32, 29)
DEDUCTIONS = (1518252, 29459)
# Indexed by j-26, in the order (triple, other).
GUARDS = [(0, 0)] * 2 + [(0, 3)] * 4 + [(3, 3)] * 2 + [(3, 63), (15, 27)]


def low_row(u, q, weight):
    first = {16: 7, 32: 6, 64: 5}[u]
    assert first == next(s for s, x in enumerate(early.prices.basic(u, q)) if x)
    endpoints = SPLIT if (u, q) == SPECIAL else FIRST
    quotes = Counter()
    count = 0
    for triple in (False, True):
        for j in range(first - 2 if triple else 0, 36):
            middle = j >= 26
            bonus = GUARDS[j - 26][not triple] if middle else 0
            assert not middle or bonus == large.extra(j, triple)
            for p, e in zip((0,) + endpoints, endpoints):
                r, rates, guard, costs, _, _ = early.prices.dated(u, q, e, j, triple)
                guard = tuple(x + bonus for x in guard)
                assert 0 < min(guard) <= max(guard) < Q
                # The forward matrix cache groups equal block prices. Every
                # flag must preserve the same set of possible arrivals.
                assert len({tuple(x != 0 for x in row) for row in rates}) == 1
                front = early.sieve.upper(q, r, max(0, first-j-1), triple)
                if not any(front):
                    continue
                prices = rates, guard, costs
                starts = (3, 4) if (u, q) == SPECIAL and e == 5 else (p,)
                for previous in starts:
                    quotes[middle, previous, e] += forward.advance(
                        u, q, j, previous, e, prices, front
                    )
                    count += 1

    def amounts(seq):
        parts = list(zip((0,) + seq, seq))
        first = sum(quotes[False, p, e] for p, e in parts)
        middle = sum(quotes[True, p, e] for p, e in parts)
        return weight * (first + spill(u, q, 34, 19)), weight * middle

    return amounts(FIRST), amounts(endpoints), count


def low(src):
    guard_counts()
    if src:
        first = take(src, "OriginalCaps", "def firstOriginal ", "if q < 29", [17]*3)
        middle = take(src, "OriginalCaps", "def middleOriginal ", "if q < 29", [17]*3)
    weights = row_weights()
    goals = {(u, q) for u in WIDTHS for q in range(29, 46)}
    assert goals == {x for x in weights if x[1] < 46}
    gaps = [{}, {}]
    digest = sha256()
    total = 0
    for u, q in sorted(goals):
        old, revised, count = low_row(u, q, weights[u, q])
        total += count
        pair = tuple(map(ceil, old))
        if src:
            k = WIDTHS.index(u)
            assert pair == (first[k][q-29], middle[k][q-29])
        digest.update(line(u, q, *pair))
        savings = DEDUCTIONS if (u, q) == SPECIAL else (0, 0)
        for i in range(2):
            cap = pair[i] - savings[i]
            assert floor(old[i] - revised[i]) == savings[i]
            gaps[i][u, q] = cap - revised[i]
        if (u, q) == SPECIAL:
            assert tuple(map(ceil, revised)) == (46833663, 1367699)
            print("Revised", u, q, "in trillionths",
                  *[floor(x * 10**12) for x in revised], flush=True)
        if q == 45:
            print("Through width", u, "forward computations", total, flush=True)
    assert total == 27880 and digest.hexdigest() == ORIGINAL
    report("First", gaps[0])
    report("Middle", gaps[1])


@cache
def paths(height):
    """Count suffixes by length, remembering only three final-generation sums."""
    end = 1 << height
    cover = [[] for _ in range(end)]
    for g in range(height):
        step = 1 << (height - 1 - g)
        for center in range(0, end + 1, 2 * step):
            left, right = max(0, center - step), min(end, center + step)
            for x in range(left, right):
                cover[x].append((left, right, g))
    assert all(len(options) == height for options in cover)

    @cache
    def suffix(previous, x):
        out = [[0, 0, 0] for _ in range(46)]
        for left, right, g in cover[x]:
            if left <= previous:
                continue
            if right == end:
                out[1][0] += 1
                out[1][1] += int(g == 0)
                out[1][2] += 1 << g
            else:
                for d, (mass, zero, carried) in enumerate(suffix(x, right)[:45], 1):
                    out[d][0] += mass
                    out[d][1] += zero
                    out[d][2] += carried
        return out

    ans = suffix(-1, 0)
    suffix.cache_clear()
    return ans


@cache
def selections(q, a, h, z):
    """Newton's identities for q rates. Keep all degrees, including the tail."""
    assert h + z <= a <= q
    values = [1]
    sums = [0]
    for d in range(1, q + 1):
        sums.append(q - a + (a - h - z) * 2**d + z * 4**d + h * 8**d)
        x = sum((-1)**(r - 1) * sums[r] * values[d - r] for r in range(1, d + 1))
        assert x >= 0 and x % d == 0
        values.append(x // d)
    assert sum(values) == 2**(q - a) * 3**(a - h - z) * 5**z * 9**h
    return values


def lane_prices(j, table):
    """Apply center shifts first, then recent shifts, then binomial diagonals."""
    stop = 40 if j < 40 else 44
    extra = int(stop == 44)
    join = Q >> (stop - j - 1)
    center = Q if extra else Q - join
    old = [[comb(n, d) * (Q + extra)**(n - d) for d in range(n + 1)]
           for n in range(46)]
    results = {}
    base = [row[:47-i] for i, row in enumerate(table[:47])]
    for c in range(46):
        grid = base
        for a in range(c, 46):
            for r in (0, 1):
                diag = [sum(comb(d, x) * grid[r + x][d - x] for x in range(d + 1))
                        for d in range(46 - a)]
                for q in range(max(a, 29), 46):
                    results[q, a, c, r] = sum(v * w for v, w in zip(diag, old[q - a]))
            grid = [[(Q + 4*extra) * x + 4*y + 16*z
                     for x, y, z in zip(row[:-1], nxt, row[1:], strict=True)]
                    for row, nxt in zip(grid, grid[1:])]
        base = [[center * x + join * y for x, y in zip(row, nxt)]
                for row, nxt in zip(base, base[1:])]
    return results


def date_terms(q, j, weight, price, states, loss):
    stop = 40 if j < 40 else 44
    D = 1 << (stop - j - 1)
    H = 45 - j
    B = 1020**5 * (2025 * 32400**8 if stop == 40 else 1)
    # Loss pays the two componentwise maxima, even if they occur at different c.
    missing = [max(price[q, q, c, r] for c in range(q + 1)) for r in (0, 1)]
    totals = [0] * (q + 1)
    coeff = paths(H)
    for c, a, h, z, y in [*states, (None, q, 3, 1, 2 * loss)]:
        if not y:
            continue
        p0, p1 = missing if c is None else (price[q, a, c, r] for r in (0, 1))
        choose = selections(q, a, h, z)
        for d in range(3, q + 1):
            count, zero, carried = coeff[d]
            if not count:
                continue
            if j < 40 and d >= 11:
                bill = 2 * count
            else:
                off = 0 if j == 39 else D * count - (zero if j < 39 else 0)
                bill = (off * p0 + carried * p1) * (2 if d >= 11 else 1)
            totals[d] += y * choose[d] * bill
    labels = [F()] * 9
    for d in range(3, q + 1):
        charge = weight * F(factorial(d) * totals[d], Q**d << 256)
        if j < 40 and d >= 11:
            charge *= min(1, F(2*q, 1 << H))
        else:
            charge /= D * B * Q**q
        labels[min(11, d) - 3] += charge
    return labels


def census(requests, joint):
    if joint is not None:
        raw = joint.read_bytes()
        if sha256(raw).hexdigest() != JOINT:
            raise ValueError("Unexpected joint transcript")
        yield from raw.decode("ascii").splitlines(keepends=True)
        return
    large.fold.validate_sources()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "prefix"
        large.fold.compile_program(exe)
        yield from large.fold.generate(exe, requests, centers=True)


def dates(src, joint):
    caps = take(src, "DateCaps", "private def dates", "def dateCap", [17]*24) if src else None
    weights = row_weights()
    keys = [(k, q, j) for q in range(29, 46) for k in range(3) for j in range(36, 44)]
    ws = {(True, k, q): weights[16 << k, q] for k, q, _ in keys}
    requests = [large.guard.spec_for(key, ws) for key in keys]
    a, b = sha256(), sha256()
    tables = [large.guard.due40(), large.guard.due44()]
    prices = {j: lane_prices(j, tables[j >= 40]) for j in range(36, 44)}
    gaps, total = {}, Counter()
    for key, spec, raw in zip(keys, requests, census(requests, joint), strict=True):
        k, q, j = key
        a.update(raw.encode("ascii"))
        states, loss = large.guard.decode(spec, raw)
        values = date_terms(q, j, ws[True, k, q], prices[j], states, loss)
        ticks = [ceil(x) for x in values]
        assert min(values) >= 0
        b.update(line(*key, *ticks))
        cap = sum(ticks)
        if caps:
            assert cap == caps[3*(j-36) + k][q-29]
        gaps[16 << k, q, j] = cap - sum(values)
        total[j] += cap
    assert a.hexdigest() == JOINT and b.hexdigest() == LABELS
    assert len(gaps) == 408 and sum(total.values()) == 114961936
    print("Date totals", *[total[j] for j in range(36, 44)])
    report("Final", gaps)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sweep", action="store_true", help="check the 78 sweep rows (default)")
    mode.add_argument("--low", action="store_true", help="check First and Middle")
    mode.add_argument("--dates", action="store_true", help="check all eight final dates")
    mode.add_argument("--all", action="store_true", help="check all four comparisons")
    parser.add_argument("--lean-src", type=Path, help="directory with the b25a597423 columns")
    parser.add_argument("--joint", type=Path, help="reuse a digest-checked final-date census")
    args = parser.parse_args()
    if args.joint and not (args.all or args.dates):
        parser.error("--joint requires --dates or --all")
    if args.all or not (args.low or args.dates):
        sweep(args.lean_src)
    if args.all or args.low:
        low(args.lean_src)
    if args.all or args.dates:
        dates(args.lean_src, args.joint)


if __name__ == "__main__":
    main()
