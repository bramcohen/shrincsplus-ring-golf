"""Evaluate the direct joint bounds with an optional extra coordinate at load 27.

All inputs come from project sources. Each row gives the load, the
ceiling in millionths of one µG and the numerator at denominator 2^544.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import comb, factorial, lcm, perm
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuRank as last
import Uniform2754WorkerThreeMenuRows as rows
import Uniform2754WorkerThreeMoments as moments
import Uniform2754WorkerThreeSixRank as six
from Uniform2754WorkerThreeSixInputs import WIDTHS, T, read, weight


Q = 1 << 500
LIMIT = 28
MASKS = range(1, 16)
UNIT = 1 << 544
ROW_DIGEST = "f0a9de4747458bcdf8501ce8c293aa0898f7f449c1b0cd77729a6c3d0bd48295"
EXTRA_DIGEST = "f8ef975cf891c646223401c0775edb815d891d5840ff2f9a8387a95b943e8dbd"
MOMENT_DIGEST = "671e4e17b019fc6ec81b3d97e949d9d8fb350e58b25542924e6d98ad10c90dae"


def up(x, den):
    return -(-x // den)


def roots():
    text = read(T + "Light")
    prices = {}
    for lit in range(1, LIMIT + 1):
        for flag, name in enumerate(("false", "true")):
            word, = re.findall(rf"\| {lit}, {name} => (0x[0-9a-f]+)", text)
            a = int(word, 16)
            for k in range(lit + 1):
                a, prices[lit, k, flag] = divmod(a, 1 << 560)
            assert not a
    return prices


def triples(u, step, phase):
    """Expand the three linear forms, then invert masks on individual digits."""
    data = six.book(u, step, phase)
    totals = defaultdict(list)
    for indices in data:
        bins = defaultdict(int)
        for freq, C, A, B in indices:
            parts = [divmod(x, 1 << 560) for x in (C, A, B)]
            assert all(x + y < 1 << 19 for x, y in parts)
            (c1, c0), (a1, a0), (b1, b0) = parts
            late = freq
            for t in range(1 if step == 1 else 26):
                act = late
                for n in range(t, 26):
                    cur = act
                    for k in range(n, LIMIT + 1):
                        bins[k, n, t] += cur
                        cur = cur*c0 + ((cur*c1) << 560)
                    act = act*a0 + ((act*a1) << 560)
                late = late*b0 + ((late*b1) << 560)
        for key, z in bins.items():
            totals[key].append(z)
    word = (1 << 560) - 1
    for (k, n, t), x in totals.items():
        assert len(x) == 16
        for j in range(k + 1):
            values = [z & word for z in x]
            x = [z >> 560 for z in x]
            for bit in (1, 2, 4, 8):
                for i in range(16):
                    if i & bit:
                        values[i ^ bit] -= values[i]
            yield (k, n, t, j), values
        assert not any(x)


def last_charges(ranks):
    """Take a peak per output at shift 500, then sum the pulse and round once."""
    peaks = Counter()
    for j, b, _, data in ranks:
        if b > 25:
            continue
        for (v, c), z in data.items():
            key = j + b, b, c, v
            peaks[key] = max(peaks[key], z)
    sums = Counter()
    for (h, b, c, v), z in peaks.items():
        sums[h, b, min(c, 6), v] += z
    finish = defaultdict(lambda: [0]*16)
    for (h, b, c, v), z in sums.items():
        finish[h, b, c][v] = up(z, 1 << (500 - 32 - 8*b))
    return dict(finish)


def books():
    """Each positive rank is rounded up to shift 32+8*n."""
    enter = {}
    tag = {}
    charge = defaultdict(lambda: [0]*16)
    for u, step in [(w, 1) for w in WIDTHS] + [(16, 7)]:
        rad = 255 if step == 1 else 1445
        for (key, v), (other, w) in zip(triples(u, step, 0), triples(u, step, 2), strict=True):
            assert key == other
            k, n, t, j = key
            den = rad*(16*rad)**k << (12*n)
            shift = 32 + 8*n
            for m in (range(1) if step == 1 else range(16)):
                a = up(max(0, v[m]) << shift, den)
                b = up(max(0, w[m] - v[m]) << shift, 2*den) if j < k else 0
                if step == 1:
                    enter[u, k, n, j] = a, b
                elif not m:
                    tag[key] = a, b
                else:
                    row = charge[k, n, j]
                    row[m] = max(row[m], a + b)
    finish = last_charges(last.all_ranks(LIMIT))
    return roots(), enter, tag, dict(charge), finish


@cache
def picks(n, mark):
    return [(v + r, r, comb(mark, r)*comb(n - mark, v) << (v + 2*r))
            for r in range(mark + 1) for v in range(n - mark + 1)]


@cache
def free_terms(n):
    return [comb(n, j) for j in range(n + 1)]


@cache
def old_polynomial(g, m, f, num, den):
    # Coefficients multiplied by den^f. Append one linear factor per slot.
    out = [1]
    for a, b in [(4, 1)]*m + [(2, 1)]*(g - m) + [(num, den)]*f:
        out = [x*b + y*a for x, y in zip(out + [0], [0] + out)]
    return out


def root_step(q, root, first):
    state = defaultdict(int)
    weights = [weight(u, q) for u in WIDTHS]
    common = lcm(*(w.denominator for w in weights))
    for u, w in zip(WIDTHS, weights):
        mult = int(common*w)*(64 // u)**q
        for lit in range(1, q + 1):
            free = q - lit
            for n in range(min(free, 25) + 1):
                mass = mult*comb(q, lit)*comb(free, n)*(u - 1)**(free - n)*u**n
                mass <<= 8*(25 - n)
                for k in range(lit + 1):
                    for tag in range(1 + min(1, lit - k)):
                        v = mass*root[lit, k, tag]
                        if v:
                            for j in range(k + n + 1):
                                for f, a in enumerate(first[u, k + n, n, j]):
                                    if a:
                                        state[j, k + n - j, lit - k, 0, f, tag, 0] += v*a
    den = common*64**q*Q << 200
    return {s: up(x, den) for s, x in state.items()}


def advance(q, state, tags, num, den):
    totals = {}
    power = [den**i for i in range(q + 1)]
    for (k, i, g, c, f, m, h), z in state.items():
        free = q - k - i - g - c
        row = totals.setdefault((k, i, g, f, m), [0]*(q + 1 - k - i - g))
        weight = z*power[q - free]
        for e, v in enumerate(old_polynomial(c, h, free, num, den)):
            row[e] += weight*v
    out = defaultdict(int)
    for (k, i, g, f, m), row in totals.items():
        for t, r, mul in picks(g, m):
            for e in range(min(len(row), 26 - t)):
                n = t + e
                K = k + n
                x = (row[e]*mul) << (8*(25 - n))
                for j in range(K + 1):
                    a, b = tags[K, n, t, j]
                    if a:
                        out[j, K - j, i, g - t, 0, f, m - r] += x*a
                    if b:
                        out[j, K - j, i, g - t, 1, f, m - r] += x*b
    return {s: up(x, power[q] << 232) for s, x in out.items()}


def early(q, source):
    state = root_step(q, source[0], source[1])
    for num, den in ((16, 15), (31, 30), (481, 480), (1, 1), (1, 1)):
        state = advance(q, state, source[2], num, den)
    return state


# Pack only the number sent to the last book. Keep the sum of last and
# assignment counts as a separate index.
STRIDE = 512
B = 1 << STRIDE


@cache
def older(N, U, M, V, H):
    """Use the two original minima, including the stale previous count."""
    out = [0]*(N + 1)
    for t, w, x in picks(U, M):
        for a, z in enumerate(free_terms(N - U)):
            b = t + a
            y = min(N - b, U - t + V)
            mark = min(y, M - w + H)
            col = old_polynomial(y, mark, N - b - y, 1, 1)
            mul = x*z << (STRIDE*b)
            for p, num in enumerate(col):
                out[b + p] += mul*num
    return out


def after_seven(block):
    """Select separately among each of two marked classes and the free class."""
    for _ in range(2):
        out = defaultdict(int)
        for (g, m, c, h, F), z in block.items():
            for n, r, w in picks(g, m):
                out[c, h, g - n, m - r, F] += w*z
        block = out
    for (U, M, V, H, F), z in block.items():
        for e, w in enumerate(free_terms(F)):
            yield U + V + F - e, U, M, V, H, z*w


def mid_rows(q, state):
    """Result by K, n, mask class, d and l. Digit b leaves d-b assignments."""
    assert all(0 <= z for z in state.values()) and sum(state.values()) < 1 << 128
    assert (1 << 128) * 13**q < B
    blocks = defaultdict(dict)
    for (k, i, g, c, f, m, h), z in state.items():
        blocks[k, i, f][g, m, c, h, q - k - i - g - c] = z
    out = defaultdict(int)
    for (k, i, f), block in blocks.items():
        middle = defaultdict(int)
        for N, U, M, V, H, w in after_seven(block):
            n = q - k - i - N
            if n <= 25:
                middle[N, U, M, V, H] += w
        # The long-mask class discards V and H. Sum identical inputs first.
        aggregate = Counter()
        for (N, U, M, V, H), w in middle.items():
            aggregate[N, U, M, 0, 0] += w
        young = [x*(B + 1)**r for r, x in enumerate(old_polynomial(i, f, 0, 1, 1))]
        for short, terms in ((True, middle), (False, aggregate)):
            combined = {}
            for (N, U, M, V, H), z in terms.items():
                dest = combined.setdefault(N, [0]*(N + 1))
                for d, x in enumerate(older(N, U, M, V, H)):
                    dest[d] += z*x
            for N, col in combined.items():
                K = q - i - N
                for d, x in enumerate(col):
                    for r, a in enumerate(young):
                        out[K, K - k, short, d + r, i - r] += x*a
    return dict(out)


def product(q, left, right):
    by_degree = [[] for _ in range(q + 1)]
    for (m, j, k), y in right.items():
        by_degree[m].append((j, k, y))
    out = defaultdict(int)
    for (n, s, h), x in left.items():
        for m in range(q + 1 - n):
            for j, k, y in by_degree[m]:
                out[n + m, s + j, h + k] += x*y
    return out


def slot_rows(q, slot, far, pad, fresh, caps):
    """Memoize all required capacities together, using Horner for repetitions."""
    fees = rows.menu(slot, far, 2)
    heights = sorted(fees)

    @cache
    def visit(i, r):
        if r <= 0:
            return rows.ONE
        if i < 0:
            return {}
        h = heights[i]
        action = rows.code(q, slot, h, r)
        if not action:
            return rows.ONE
        out = Counter()
        if action == 1:
            for v in heights[: i + 1]:
                part = rows.push(q, visit(i, r - v), fees[v], pad, fresh)
                rows.add(out, part, up(rows.PRECISION*min(v, r), r))
        else:
            assert action == 2
            for m in range(min(q, up(r, h)), -1, -1):
                out = rows.push(q, out, fees[h], pad, fresh)
                rows.add(out, visit(i - 1, r - m*h), rows.split(m))
        return out

    ans = [visit(len(heights) - 1, max(0, r)) for r in caps]
    visit.cache_clear()
    return ans


def front_rows(q, big):
    pad = rows.charge(q, big, 170)
    late = {i: slot_rows(q, 4 + i, False, pad, False, [rows.invoice(q, 29 + i, q)])[0]
            for i in range(1, 4)}
    for d in range(4):
        sides = []
        for far, width in ((False, 512), (True, 256)):
            base = width - rows.window(q, 7 - d, width) - 2*q
            caps = [base - k*((2 << d) - 2) for k in range(q + 1)]
            sides.append(slot_rows(q, d, far, pad, False, caps))
        for k, (local, other) in enumerate(zip(*sides)):
            head = Counter(local)
            rows.add(head, rows.push(q, other, (1024, 2, 0, 0), pad, False), rows.PRECISION)
            for m in range(1 << d, 16, 2 << d):
                part = head
                for i in range(d + 1, 4):
                    if m >> i & 1:
                        part = product(q, part, late[i])
                yield k, m, part


def rear_rows(q, big):
    pad = rows.charge(q, big, 104)
    tail = {}
    isolated = sorted({n if n <= 5 else min(11, q, max(10, n)) for n in range(q + 1)})
    for i in range(4):
        for fresh in (False, True):
            ids = [q] + (isolated if fresh and i >= 2 else [])
            caps = [min(rows.invoice(q, 33 + i, z) for z in range(n + 1)) for n in ids]
            vals = slot_rows(q, 8 + i, False, pad, fresh, caps)
            tail[i, fresh] = vals[0]
            for h, poly in zip(ids[1:], vals[1:]):
                yield 1 << i, h, poly
    for v in range(16):
        if v in (4, 8):
            continue
        part = rows.ONE
        for i in reversed(range(4)):
            if v >> i & 1:
                out = Counter()
                for fresh in (False, True):
                    suffix = {key: z for key, z in part.items() if (key[0] == 0) == fresh}
                    if suffix:
                        rows.add(out, product(q, tail[i, fresh], suffix))
                part = out
        yield v, 0, part


def rear_id(v, h):
    return (16 + h if v == 4 else 28 + h if v == 8 else v)


def rear_class(v, h):
    if v != 4 and v != 8:
        return v.bit_count()
    # Non-isolated cardinalities use 0 through 4. Use 5 + special for the rest.
    band = h if h <= 5 else 6 if h == 10 else 7
    return 5 + band.bit_count() + (v == 8)


def prepare(q, big, *, nonempty=False):
    """Take coefficientwise maxima in one region before any saturation."""
    raw = {}
    for k, m, poly in front_rows(q, big):
        assert all(s == 0 for n, s, y in poly)
        raw[k, m] = {(n, y): x for (n, s, y), x in poly.items() if n <= q - k}
    first = {}
    for k in range(q + 1):
        pool = defaultdict(Counter)
        for m in MASKS:
            pool[0] |= Counter(raw[k, m])
            if big and k < 5:
                pool[m.bit_count()] |= Counter(raw[k, m])
        first[k, 0] = dict(pool[0])
        if k < 5:
            for m in MASKS:
                first[k, m] = dict(pool[m.bit_count()]) if big else raw[k, m]
    tail = {}
    peaks = defaultdict(Counter)
    for v, h, poly in rear_rows(q, big):
        group = rear_class(v, h)
        if v or not nonempty:
            peaks[-1] |= Counter(poly)
        if q >= 13:
            peaks[group] |= Counter({key: z for key, z in poly.items() if big or key[1] >= 4})
        if h <= 5:
            tail[rear_id(v, h)] = (group, poly)
    rear = {-1: peaks[-1]}
    for key, (group, poly) in tail.items():
        rear[key] = dict(poly)
        rear[key].update(peaks[group])
    return first, rear


# Store coefficients below the cutoff and total mass. Recover the
# saturated coefficient by exact subtraction before each ceiling or dot.


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def times(x, n):
    return tuple(a*n for a in x)


def full(x, cut=4):
    return (*x[:cut], sum(x))


def buckets(x):
    tail = x[-1] - sum(x[:-1])
    assert tail >= 0
    return (*x[:-1], tail)


def mul(x, y):
    a, b, c, d = x[:4]
    r, s, t, u = y[:4]
    low = (a*r, a*s + b*r, a*t + b*s + c*r, a*u + b*t + c*s + d*r)
    assert len(x) == len(y) in (5, 6)
    if len(x) == 6:
        low += (a*y[4] + b*u + c*t + d*s + x[4]*r,)
    return (*low, x[-1]*y[-1])


def front_terms(row, cut=4):
    out = defaultdict(lambda: [0]*(cut + 1))
    for (n, h), x in row.items():
        for r in range(h + 1):
            t = h - r
            out[n - r, r][min(cut, t)] += (comb(h, r)*x) << (7*t)
    return {key: full(x, cut) for key, x in out.items()}


def rear_terms(row, cut=4):
    out = defaultdict(lambda: [0]*(cut + 1))
    for (e, s, y), x in row.items():
        out[e, s][min(cut, y)] += x << (7*y)
    return {key: full(x, cut) for key, x in out.items()}


def overlap(q, k, panels, cut=4):
    # Common extra 42*p bits for the overlap denominator.
    for p in range(q - k + 1):
        for d in range(p + 1):
            # Each region uses one pair of menus for the whole r range.
            # The last region applies to every front degree when e > 12.
            boundary = min(k + 1, max(0, 13 - (p - d)))
            for big, orders, marks in (
                (False, range(min(12, p) - d + 1), range(boundary)),
                (True, range(max(0, 13 - d), p - d + 1), range(boundary)),
                (True, range(p - d + 1), range(boundary, k + 1)),
            ):
                if not orders or not marks:
                    continue
                out = [0]*(cut + 1)
                for r in orders:
                    a = panels[big].get((d, r))
                    if a:
                        m = perm(p - d, r) << (42*(p - r))
                        for i, x in enumerate(a):
                            out[i] += x*m
                if out[-1]:
                    yield p, d, big, marks, tuple(out)


def compose_fees(left, right, cut=4):
    # One direct sum at each (s, p), with the original high-degree decision.
    cols = defaultdict(lambda: [0]*(cut + 1))
    for p, d, big, marks, x in left:
        row = right[big]
        for s in marks:
            e = p - d + s
            z = row.get((e, s))
            if z:
                acc = cols[s, p]
                for i, v in enumerate(mul(x, z)):
                    acc[i] += v
    out = {}
    for (s, p), a in cols.items():
        shift = 93*p + 48*s - 64
        num = factorial(p) << max(0, -shift)
        den = 1 << max(0, shift)
        r = [up(num*x, den) for x in buckets(a)]
        out[s, p] = full(r, cut)
    return out


def all_fees(q, books, k, rears, cut=4):
    fs = {}
    for m in range(16 if k < 5 else 1):
        inputs = [front_terms(f[k, m], cut) for f, _ in books]
        left = list(overlap(q, k, inputs, cut))
        for idx, right in rears.items():
            if (m == 0) == (idx == -1):
                fs[m, idx] = compose_fees(left, right, cut)
    return fs


def fee_inputs(q, cut=4):
    books = [prepare(q, big) for big in range(1 + (q >= 13))]
    rears = {v: [rear_terms(tab[v], cut) for _, tab in books] for v in books[0][1]}
    for k in range(q + 1):
        yield k, all_fees(q, books, k, rears, cut)


@cache
def factors(low, medium, cut=4):
    z = (1,) + (0,)*(cut - 1) + (1,)
    for w in [1]*low + [4]*medium:
        z = mul(z, (16, w) + (0,)*(cut - 2) + (16 + w,))
    return z


def prices(q, numerators, cut=4):
    out = []
    for c in range(min(q, 6) + 1):
        col = [0]*(cut + 1)
        for i in range(q - c + 1):
            t = up(numerators[c][i] << 74, moments.DEN << (7*i))
            col[min(i, cut)] = max(col[min(i, cut)], t)
        out.append(col)
    return out


def hot_rows(q, last_book, numerators, cut=4):
    z = prices(q, numerators, cut)
    env = [times(row, 16**c) for c, row in enumerate(z)]
    right = {}
    for h in range(q + 1):
        for c in range(min(h, 7)):
            r = env[c]
            env[c] = [16*x + 8*y for x, y in zip(r, r[1:] + r[-1:])]
        for b in range(min(h, 25) + 1):
            masks = [(0,)*(cut + 1)]*16
            for c in range(min(h, 6) + 1):
                for v, x in enumerate(last_book.get((h, b, c), ())):
                    if x:
                        masks[v] = plus(masks[v], times(env[c], x))
            right[h, b] = masks + [tuple(map(sum, zip(*masks)))]
    return right


def left_words(k, j, charge):
    # At mask 0 return the sum for the coarse case, still split by class.
    weights = defaultdict(list)
    summed = Counter()
    for n in range(min(25, k) + 1):
        for m, x in enumerate(charge[k, n, j]):
            if x:
                z = x << (8*(25 - n))
                w = (n, bool(m & 3), z)
                if k < 5:
                    weights[m].append(w)
                summed[n, bool(m & 3)] += z
    weights[0] = [(n, s, x) for (n, s), x in summed.items()]
    return weights


def left_rows(k, d, length, g, weights, ids, cut=4):
    # One packed column per l, with b increasing up the digits.
    out = {}
    for m in ids:
        digits = [sum(z*g.get((k, n, short, d, l), 0) for n, short, z in weights[m])
                  for l in range(length + 1)]
        for b in range(min(25, d) + 1):
            row = [0]*(cut + 1)
            for l, x in enumerate(digits):
                v = (x >> (STRIDE*b)) & (B - 1)
                if v:
                    scale = up(v, 1 << 232)
                    for i, t in enumerate(factors(length - l, l, cut)):
                        row[i] += scale*t
            if row[-1]:
                out[b, m] = tuple(row)
    return out


def dot(x, r):
    return sum(a*b for a, b in zip(buckets(x), r, strict=True))


def menu_fold(a, fee, p, cut=4):
    ans = (0,)*(cut + 1)
    for s in range(a + 1):
        f = fee.get((s, p))
        if f:
            val = mul(factors(0, a - s, cut), f)
            ans = plus(ans, times(val, perm(a, s) << (a - s)))
    return ans


def contract(q, src, numerators, g, panels, cut=4):
    """Sum the dot products. The k loop here runs over K in the note."""
    assert max(max(z) for z in src[3].values()) < (1 << 34)
    assert (1 << 128)*13**q*15*(1 << 234) < B
    terminal = hot_rows(q, src[4], numerators, cut)
    total = 0
    for k, charges in panels:
        masks = range(16 if k < 5 else 1)
        for j in range(k + 1):
            a = k - j

            @cache
            def take(m, key, p):
                return menu_fold(a, charges[m, key], p, cut)

            weights = left_words(k, j, src[3])
            for d in range(q - k + 1):
                left = left_rows(k, d, q - k - d, g, weights, masks, cut)
                for b in range(min(25, d) + 1):
                    h = j + b
                    p = d - b
                    r = terminal[h, b]
                    block = 0
                    if k >= 5 or h >= 6:
                        u = left.get((b, 0))
                        if u:
                            block = dot(mul(u, take(0, -1, p)), r[16])
                    else:
                        for m in MASKS:
                            u = left.get((b, m))
                            if u:
                                for v in range(16):
                                    if any(r[v]):
                                        f = take(m, rear_id(v, h), p)
                                        block += dot(mul(u, f), r[v])
                    shift = 202 + 8*b + a + 4*q - 2*p
                    total += block << (544 - shift)
            take.cache_clear()
    return total


def terminal_inputs():
    pos = moments.differences(moments.numerators(moments.ROOT, LIMIT), LIMIT)
    assert moments.digest(pos) == MOMENT_DIGEST
    data = [[pos.get((c, i), 0) for i in range(LIMIT + 1)] for c in range(6)]
    return data + [[moments.DEN] + [0] * LIMIT]


def dimensions(q, state, g, panels, totals):
    """Count stored rows and all final lanes, including structural zeros."""
    totals["states"] += len(state)
    totals["columns"] += len(g)
    totals["digits"] += sum(d + 1 for k, n, short, d, l in g)
    totals["without_class"] += len({(k, n, d, l) for k, n, short, d, l in g})
    for k, charges in panels:
        totals["fees"] += sum(map(len, charges.values()))
        for j in range(k + 1):
            for d in range(q - k + 1):
                for b in range(min(25, d) + 1):
                    if k < 5 and j + b < 6:
                        totals["fine"] += 15*16
                    else:
                        totals["coarse"] += 1
        yield k, charges


def evaluate(q, source, table, totals=None, cut=4):
    assert cut in (4, 5)
    state = early(q, source)
    g = mid_rows(q, state)
    panels = fee_inputs(q, cut)
    if totals is not None:
        panels = dimensions(q, state, g, panels, totals)
    return contract(q, source, table, g, panels, cut)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--load", type=int, choices=range(3, LIMIT + 1))
    parser.add_argument("--counts", action="store_true", help="report table sizes on stderr")
    parser.add_argument("--refine27", action="store_true", help="keep index four at load 27")
    args = parser.parse_args()
    totals = Counter() if args.counts else None
    table = terminal_inputs()
    source = books()
    total = 0
    digest = sha256()
    for q in ([args.load] if args.load else range(3, LIMIT + 1)):
        cut = 5 if args.refine27 and q == 27 else 4
        z = evaluate(q, source, table, totals, cut)
        cap = up(10**6 * z, UNIT)
        assert (cap - 1) * UNIT < 10**6 * z <= cap * UNIT
        line = f"{q} {cap} {z:#x}"
        print(line, flush=True)
        digest.update((line + "\n").encode("ascii"))
        total += cap
    if not args.load:
        assert digest.hexdigest() == (EXTRA_DIGEST if args.refine27 else ROW_DIGEST)
        print("direct millionths", total, "room under 1136", 1136 * 10**6 - total)
        if args.refine27:
            assert total + 117578906 <= 1136 * 10**6
        print("rows sha256", digest.hexdigest())
    if totals is not None:
        totals["older"] = older.cache_info().currsize
        for key in sorted(totals):
            print(key, totals[key], file=sys.stderr)


if __name__ == "__main__":
    main()
