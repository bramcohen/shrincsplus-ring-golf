"""Exact integer mask inversion for the grouped terminal charge. Python 3.11+."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, perm
import json
import struct

import Uniform2754ChainFootprintDue as due

Q = 28
RETAINED = 8
SHIFT = 576
BASE = 1 << SHIFT
GUARD = sum((BASE >> 1) << (SHIFT * j) for j in range(Q + 1))
ONES = GUARD >> (SHIFT - 1)


@cache
def inputs():
    spec = json.loads(due.source("UniformSum.json"))
    seq = [spec["top"], spec["second"]]
    for c, total, count in spec["middle"]:
        n = sum(sum(x) == total for x in product(range(c + 1), repeat=4))
        weights = [(i + 1) * count // n - i * count // n for i in range(n)]
        seq.append(([c] * 4, total, weights))
    assert all(seq[w] == seq[2] for w in range(3, 8))
    return seq


@cache
def cdf(w):
    caps, total, weights = inputs()[w]
    words = [x for x in product(*(range(c + 1) for c in caps)) if sum(x) == total]
    population = [(x, m) for x, m in zip(words, weights, strict=True) if m]
    radix = sum(weights)
    assert 0 < radix <= 2025 and all(v >= 0 for v in weights)
    target = []
    for goal, weight in population:
        freq = [0] * 16
        for owner, count in population:
            cmp = sum(1 << i for i in range(4) if owner[i] < goal[i])
            freq[cmp] += count
        for bit in (1, 2, 4, 8):
            for y in range(16):
                if not y & bit:
                    freq[y] += freq[y | bit]
        assert freq[0] == radix and freq[15] == 0
        target.append((weight, tuple(freq)))
    return radix, target


def atoms(w, y, boost):
    """Pairs (release, survivor), with a common denominator 16 times the radix."""
    radix, targets = cdf(w)
    den = 16 * radix
    rows = Counter()
    for weight, freq in targets:
        left = sum((8 >> j) * freq[y & ((1 << j) - 1)] for j in range(4) if not y >> j & 1)
        root = (left, freq[y])
        assert sum(root) <= den
        choices = []
        for i in range(4):
            release = 0 if y >> i & 1 else den
            release += 16 * boost * freq[y & (1 << i)]
            release += sum(((16 >> j) << i) * freq[y & ((1 << j) - (2 << i))]
                           for j in range(i + 1, 4) if not y >> j & 1)
            live = (2 << i) * freq[y & (16 - (2 << i))]
            assert release >= 0 and live >= 0 and release + live <= 4 * den
            choices.append((release, live))
        rows[root, tuple(choices)] += weight
    assert sum(rows.values()) == radix
    return den, rows


def domains(w, start):
    """Exact loss masks by required mask, including all prefix and terminal uses."""
    out = defaultdict(set)
    for incoming in range(2):
        for d in range(16):
            masks = {(2 * d + incoming) & 15}
            if w == 2:
                h = d
                while h:
                    masks.add(2 * (d ^ h) + incoming)
                    h &= h - 1
            if w == 8:
                masks = {0}
            for m in masks:
                if m & ((1 << start) - 1) == 0:
                    out[m].add(d)
    return {m: sorted(v) for m, v in sorted(out.items())}


def mul(x, pair):
    return x * pair[0] + ((x * pair[1]) << SHIFT)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


@cache
def ranked(w, start, y, boost):
    den, rows = atoms(w, y, boost)
    grouped = []
    for (root, choices), weight in rows.items():
        early, late = (0, 0), (0, 0)
        for i in range(start, 4):
            if i < 2:
                early = plus(early, choices[i])
            else:
                late = plus(late, choices[i])
        assert sum(early) + sum(late) <= 16 * den
        grouped.append((weight, root, choices, early, late))
    return den, grouped


def prepared(w, start, m, y, boost):
    den, rows = ranked(w, start, y, boost)
    merged = defaultdict(int)
    for weight, root, choices, early, late in rows:
        base = weight
        for i in range(4):
            if m >> i & 1:
                base = mul(base, plus(choices[i], (den, 0)))
        if w == 8:
            early = plus(early, late)
        merged[root, early, late] += base
    return merged


@cache
def schedule(w, r):
    """Products in one word. Keys are (k, free, early), or -1 for both sides."""
    stop = Q - 2 * r
    keys = [(0, 0, 0)]
    program = {}
    # Extend by a live owner, a first-side entrant, a second-side entrant or either.
    for k in range(stop + 1):
        if k:
            program[k, 0, 0] = ((k - 1, 0, 0), 0)
        if w == 0:
            continue
        for n in range(1, stop - k + 1):
            if w == 8 or n + 2 * r <= RETAINED:
                for e in range(n + 1):
                    if e:
                        program[k, n, e] = ((k, n - 1, e - 1), 1)
                    else:
                        program[k, n, 0] = ((k, n - 1, 0), 2)
            if w != 8:
                program[k, n, -1] = ((k, n - 1, -1 if n > 1 else 0), 3)
    keys.extend(program)
    index = {key: i for i, key in enumerate(keys)}
    steps = [(index[parent], op) for parent, op in program.values()]
    assert all(j <= i for i, (j, _) in enumerate(steps))
    return keys, steps, index


def cumulative(w, start, m, y, boost, steps):
    data = prepared(w, start, m, y, boost)
    out = [0] * (len(steps) + 1)
    for (root, early, late), seed in data.items():
        pairs = (root, early, late, plus(early, late))
        row = [seed]
        out[0] += seed
        for i, (j, op) in enumerate(steps, 1):
            x = row[j]
            if x:
                a, b = pairs[op]
                x = x * a + ((x * b) << SHIFT)
                out[i] += x
            row.append(x)
    return out


def exact(w, start, m, masks, boost, steps):
    result = {d: [0] * (len(steps) + 1) for d in masks}
    for y in range(16):
        active = [d for d in masks if y & d == d]
        if not active:
            continue
        upper = cumulative(w, start, m, y, boost, steps)
        for d in active:
            old = result[d]
            if (y ^ d).bit_count() & 1:
                result[d] = [a - b for a, b in zip(old, upper)]
            else:
                result[d] = [a + b for a, b in zip(old, upper)]
    return result


def lanes(x, degree):
    # The signed lane bound is far below BASE/2. A borrowed limb would
    # have its guard bit set, or the whole packed integer would be negative.
    assert 0 <= x < 1 << (SHIFT * (degree + 1)) and x & GUARD == 0
    return ((x + GUARD - ONES) & GUARD).bit_count()


def check_sides(table, keys, idx, r):
    checked = 0
    for j, (k, n, e) in enumerate(keys):
        if e == -1 and n + 2 * r <= RETAINED:
            total = sum(comb(n, a) * table[idx[k, n, a]] for a in range(n + 1))
            assert total == table[j]
            checked += 1
    return checked


def total_bound(w, start, m, boost, k, n, e):
    """Unrestricted sum of the raw numerator over every exact mask and survivor."""
    radix, _ = cdf(w)
    r = m.bit_count()
    if e == -1:
        choices = (4 - start) ** n
    else:
        early = 4 if w == 8 else max(0, 2 - start)
        late = 4 - max(2, start)
        choices = early ** e * late ** (n - e)
    return (radix * (16 * radix) ** (k + n + r) * (3 + boost) ** r
            * (2 + boost) ** n * choices)


def validated(w, start, m, masks, boost, stats):
    r = m.bit_count()
    keys, steps, index = schedule(w, r)
    rows = exact(w, start, m, masks, boost, steps)
    for values in rows.values():
        stats["merge"] += check_sides(values, keys, index, r)
    for i, (k, n, e) in enumerate(keys):
        degree = k + n + r
        total = 0
        for values in rows.values():
            x = values[i]
            nz = lanes(x, degree)
            stats["raw"] += degree + 1
            stats["positive"] += nz
            total += x % (BASE - 1)
        bound = total_bound(w, start, m, boost, k, n, e)
        assert total <= bound < BASE // 32
        if len(masks) == 16:
            assert total == bound
            stats["complete"] += 1
    return rows


def ordinary(w, start, p, q, stats):
    """Resolve the zero-loss plain prefix with full and late-only entrants."""
    radix, _ = cdf(w)
    keys, _, index = schedule(w, 0)
    for k, n, full in keys:
        if full < 0 or (w != 2 and full != n):
            continue
        unrestricted = 0
        narrow = 0
        for early in range(full + 1):
            j = index[k, n, early]
            unrestricted += comb(full, early) * p[j]
            narrow += comb(full, early) * q[j]
        if full == n:
            j = index[k, n, -1 if n else 0]
            assert unrestricted == p[j] and narrow == q[j]
        lanes(unrestricted, k+n)
        lanes(narrow, k+n)
        lanes(unrestricted - narrow, k+n)
        stats["plain comparisons"] += 1
        head = (w, start, 0, 0, k, n, full)
        den = radix * (16 * radix)**(k + n) * 4096**n
        yield head + (5,), narrow, 1, den
        yield head + (6,), unrestricted - narrow, 1, 2 * den


def transfers(w, start, m, masks, stats):
    """Yield key, packed polynomial, multiplier and denominator of each transfer.

    Key = (word, first slot, required mask, loss mask, live, new, early, mode).
    For word eight 'early' counts unrestricted activations. For pooled rows it
    is -1. Mode 4 denotes an unsplit transfer, modes 0..3 the four prefix tags.
    For modes 5 and 6, 'early' is the unrestricted count and the tag is mode-5.
    All include the new-label power of 1/4096. Badge factors stay outside.
    """
    r = m.bit_count()
    a = 2 * (m & 3).bit_count()
    b = 2 * r - a
    radix, _ = cdf(w)
    keys, _, _ = schedule(w, r)
    normal = validated(w, start, m, masks, 1 if w == 8 else 2, stats)
    thin = None if w == 8 else validated(w, start, m, masks, 0, stats)
    if w != 8 and m == 0:
        yield from ordinary(w, start, normal[0], thin[0], stats)
    for d in masks:
        for i, (k, n, e) in enumerate(keys):
            count = n + 2 * r
            den = radix * (16 * radix) ** (k + n + r) * 4096**count
            head = (w, start, m, d, k, count)
            p = normal[d][i]
            if w == 8:
                yield head + (e, 4), p, 1, den
                continue
            q = thin[d][i]
            degree = k + n + r
            stats["difference"] += degree + 1
            stats["sends"] += lanes(p - q, degree)
            outer = 4**max(0, r - 1)
            if e == -1 or n == 0:
                lanes(p + q, degree)
                yield head + (-1, 4), p + q, outer * perm(count, 2*r), den * 2
            if e >= 0:
                roles = perm(e + a, a) * perm(n - e + b, b)
                assert comb(count, e+a) * roles == perm(count, 2*r) * comb(n, e)
                yield head + (e + a, 3 if m else 0), q, roles * outer, den
                yield head + (e + a, 2 if m else 1), p - q, roles * outer, den * 2


def upper(num, den):
    """Least upward 64-bit approximation, as mantissa times a power of two."""
    if num == 0:
        return 0, 0
    assert num > 0 and den > 0
    shift = num.bit_length() - den.bit_length()
    if (num << max(0, -shift)) < (den << max(0, shift)):
        shift -= 1
    shift -= 63
    a, b = num << max(0, -shift), den << max(0, shift)
    top = (a - 1) // b + 1
    assert (top - 1) * b < a <= top * b
    assert 1 << 63 <= top <= 1 << 64
    assert (top * b - a) << 63 <= a
    if top == 1 << 64:
        return top >> 1, shift + 1
    return top, shift


def rounded(stream, stats, digest):
    """Visit each coefficient in increasing survivor order, including zeros."""
    for key, x, factor, den in stream:
        w, _, m, _, k, count, _, mode = key
        degree = k + count - m.bit_count()
        kind = "final" if w == 8 else "pooled" if mode == 4 else "split"
        if mode in (5, 6):
            kind = "ordinary"
        stats["rows"] += 1
        stats[kind] += degree + 1
        raw = x.to_bytes((degree + 1) * (SHIFT // 8), "little")
        digest.update(struct.pack("<6BbB", *key))
        for lane, in struct.iter_unpack("<72s", raw):
            value = int.from_bytes(lane, "little") * factor
            top, shift = upper(value, den)
            digest.update(struct.pack("<Qh", top, shift))
            if top:
                stats["nonzero"] += 1
                stats["inexact"] += int((top * den << max(0, shift)) !=
                                        (value << max(0, -shift)))


STAGES = ((0, 4), (1, 3), (1, 2), (1, 1), (2, 0), (8, 0))


def audit(stages, digest=None):
    """Supply an update/hexdigest sink to consume the dyadic stream as it is checked."""
    if digest is None:
        digest = sha256()
    total = Counter()
    for w, start in stages:
        stats = Counter()
        for m, masks in domains(w, start).items():
            rounded(transfers(w, start, m, masks, stats), stats, digest)
        total.update(stats)
        print("Word and first slot", w, start, dict(stats), flush=True)
        ranked.cache_clear()
    if stages == STAGES:
        assert total["raw"] == 5116984 and total["difference"] == 1767372
        assert total["positive"] == 4508230 and total["sends"] == 1440580
        assert total["merge"] == 26900 and total["complete"] == 9427
        assert total["split"] == 2118564 and total["pooled"] == 751560
        assert total["final"] == 1582240
    print("Total", dict(total))
    print("Dyadic transfer digest", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the audit assertions execute.")
    audit(STAGES)
