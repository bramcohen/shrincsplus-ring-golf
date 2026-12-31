"""Cross-check InteriorCheap without using its packed arithmetic as the oracle."""

import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import factorial
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from BandGuardClosed2752 import polynomial
import Uniform2754WorkerThreeInteriorCheap as C

F = C.F
W = F.W


def field(word, i):
    return (word >> (C.WIDTH * i)) & C.DIGIT


def digits(word, n):
    """Read each field once, including zero padding. Too many bits cause overflow."""
    size = C.WIDTH // 8
    raw = word.to_bytes(n * size, "little")
    return [int.from_bytes(raw[i:i+size], "little") for i in range(0, len(raw), size)]


def guard_check():
    """Use subset inversion for strict growth and the path polynomial for private bits."""
    words = W.CH
    bits = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", words.alphabet(), re.M)[1], 16)
    ranks = Counter()
    for i in range(255):
        z = (bits >> (16*i)) & 65535
        ranks[z & 15, z >> 4 & 15, z >> 8] += 1
    offsets = [x for x in range(1, 2049) if (4*x+3) % 2049 <= 6]
    assert len(offsets) == 6
    centers = list(words.columns(0, ranks))
    extras = [v for x in offsets for v in words.columns(x, ranks)]
    counts = [[0] * 5 for _ in range(13)]
    private = [[0] * 5 for _ in range(13)]

    def invert(values):
        for bit in (1, 2, 4, 8):
            for m in range(16):
                if m & bit:
                    values[m] -= values[m ^ bit]
        assert min(values) >= 0
        return values

    for target, mult in centers:
        def subset(columns):
            hist = Counter()
            for word, w in columns:
                hist[words.mask(word, target)] += w
            return [sum(n for b, n in hist.items() if b & m == b) for m in range(16)]

        inside, other = subset(centers), subset(extras)
        # From initial union i count all next unions contained in m.
        rows = [invert([v if i & m == i else 0 for m, v in enumerate(other)]) for i in range(16)]
        x, y = words.children(target.opp)
        vertices = {target.sib: 1, target.leaf: 2, x: 4, y: 8}
        path = tuple(vertices[i] for i in range(4))
        z = 2**64
        assert z > 7 * 6120**4
        finish = []
        for i in range(16):
            weights = Counter()
            for mask, w in enumerate(rows[0]):
                if mask & ~i:
                    weights[mask & ~i] += w * z
            value = polynomial(weights, 15 ^ i, path)
            assert value < z**5
            finish.append([value // z**h % z * factorial(h) for h in range(5)])
        for c in range(13):
            v = invert([n**c for n in inside])
            for h in range(5):
                private[c][h] += mult * sum(v[i] * finish[i][h] for i in range(16))
            for h in range(5):
                counts[c][h] += mult * v[15]
                v = [sum(v[i] * rows[i][z] for i in range(16) if i != z) for z in range(16)]
    assert counts == C.guard_counts(False) and private == C.guard_counts(True)
    assert all(x <= y for row, full in zip(private, counts, strict=True)
               for x, y in zip(row, full, strict=True))
    assert all(x <= y for row, full in zip(counts, words.union_counts(), strict=True)
               for x, y in zip(row, full, strict=True))
    print("Guard coefficients", sum(map(len, counts)), "strict and", sum(map(len, private)), "private")


@lru_cache(maxsize=256)
def unpack(op):
    """Produce the sparse rows of the original scalar advance from the three digit planes."""
    k, n, t = op.shape
    rows = []
    for c in range(k):
        row = []
        for h in range(n):
            data = [0] * 6
            for tag in range(t):
                i = (c*t + tag) * n + h
                j = 3 if tag or op.marked else 0
                data[j:j+3] = [field(word, i) for word in op[2:]]
            if any(data):
                row.append((h, *data))
        rows.append(tuple(row))
    return tuple(rows)


def scalar(op, values, f):
    """Check the middle product on rounded inputs. Return the ordinary unshifted sum."""
    left = values[2*f % 8]
    right = values.get((2*f + 1) % 8, left)
    s = max(0, max(a for a, _ in left + right).bit_length() - 87)
    children = {i: tuple((F.ceildiv(a, 2**s), F.ceildiv(b, 2**s)) for a, b in v)
                for i, v in ((2*f % 8, left), ((2*f+1) % 8, right))}
    rows = unpack(op)
    reference = F.advance(rows, children, f)
    assert C.advance(op, values, f) == tuple((a * 2**s, b * 2**s) for a, b in reference)
    return F.advance(rows, values, f)


def audit(shard, profile, compare_ticks):
    cases = advances = zero = 0
    digest = sha256()

    def compare(op, values, f):
        nonlocal advances
        advances += 1
        return scalar(op, values, f)

    for (i, e), band in C.selected(compare_ticks).items():
        if C.T.frozen.LOADS.index(band.q) % 4 != shard:
            continue
        direct = band.compute(profile, step=compare)
        upper = band.compute(profile)
        assert 0 <= direct <= upper and (band.x is None or upper <= band.x)
        cases += 1
        zero += int(upper == 0)
        digest.update(f"{i} {e} {direct} {upper}\n".encode("ascii"))
    print("Shard", shard, "cases", cases, "zeros", zero, "advances", advances)
    print("Digest", digest.hexdigest())


def catalog():
    """Cover every possible translation for the plan, using only the lower site bound qU."""
    cores, tails = set(), set()
    work = {}
    for b in C.selected(False).values():
        first = next(i for i, v in enumerate(F.X.basic(b.u, b.q)) if v)
        pending = 0
        for z in reversed(range(11)):
            book = min(2, z) if z < 8 else 3
            k, l = F.limits(book)
            hi = F.J.cap(b.u, z, b.e)
            lo = F.J.cap(b.u, z, b.previous) if b.previous else 0
            nt = 1 + int(0 < lo < hi)
            counts = work.setdefault((k + int(z != 0), l + 1, nt), Counter())
            active = [d for d in range(4) if 4*z+d >= first]
            support = sum(1 << d for d in active)
            local = [d for d in range(4) if b.j < 4*z+d <= b.j + (2 if b.triple else 6)]
            force = [-1] + [d for d in local if d in active]
            flags = (1 << min(3, z)) if z <= 9 else 4
            batches = flags if z in (0, 10) else flags // 2
            ops = flags * (len(force) + len(local))
            counts["folds"] += ops
            counts["charged"] += (4 - (z == b.j // 4)) * ops - flags * len(local)
            counts["advances"] += ops + flags * pending
            pending = 0 if z == b.j // 4 else pending + len(force) - 1 + len(local)
            for d in force:
                a = k-1 + (4 if support else 0) + (d >= 0)
                for x in range(min(b.q, a) if support else a, a+1):
                    cores.add(C.Shape(book, support, d, min(hi, x), min(lo, x), x, nt))
                for x in (range(min(b.q, k), k+1) if support else [0]):
                    tails.add(C.Shape(book, support, d, hi, lo, x, nt))
                counts["inputs"] += batches
                terms = 5 if d >= 0 else (4 + 4*len(active) if support else 1)
                counts["core"] += batches * terms
                counts["tail"] += batches * (15 - (d >= 0)) if support else 0
        assert not pending
    print("Shapes", len(cores), len(tails))
    keys = ("inputs", "core", "tail", "folds", "charged", "advances")
    print("k n tags", *keys)
    for shape, counts in sorted(work.items()):
        print(*shape, *(counts[k] for k in keys))
    total = sum(work.values(), Counter())
    print("Total", *(total[k] for k in keys))
    return cores, tails


def check_core(key):
    """Use the untranslated, dated products and scalar law fields of Fold."""
    book, support, forced, hi, lo, a, _ = key
    k, l = F.limits(book)
    days = [d for d in range(4) if support >> d & 1]
    sites = tuple((a*C.U + 13 if d == days[0] else C.BASE-1-d) if d in days else 0
                  for d in range(4))
    raw = C.core_fast(key, sites)
    expect = [0] * (16 * key.length)
    for c in range(k):
        rows = F.R.weights(sites, c, forced)
        for m, terms in enumerate(rows[:5 if support else 1]):
            runs = c + m + (forced >= 0)
            if runs > a:
                continue
            for h in range(min(W.sizes(book)[2], runs) + 1):
                if runs - h > hi:
                    continue
                tag = int(not lo or runs-h > lo)
                idx = key.index(c, min(h, l), tag)
                for day, order, mult in terms:
                    word, _ = F.masks(book, support, day)[c, h, order]
                    v = mult * 16**max(h-l, 0)
                    for mask in range(16):
                        expect[mask*key.length + idx] += v * (word & F.R.MASK)
                        word >>= F.R.FIELD
                    assert not word
    fields = digits(raw, len(expect))
    for value, w in zip(fields, expect, strict=True):
        fee = F.ceildiv(w * C.DEN, F.R.MASS)
        assert fee <= value <= fee + 20
    return raw, fields


def check_fold(key, raw, fields, bits):
    """Read each mask independently and sum before taking the ceiling."""
    H = 1 << bits
    slots = tuple(F.P.Slot((i+1) * F.COST // 7, 180+i*80) for i in range(4))
    k, n, nt = key.size
    for rel, last, free in ((-1, False, 8), (1, False, 4), (4, False, 0), (-1, True, 0)):
        required = 1 << rel if 0 <= rel < 4 else 0
        left, right = C.split_fast(key, raw, slots, rel, last, free, bits)
        for idx in range(key.length):
            c, h = idx // (n*nt), idx % n
            fees = []
            for i, slot in enumerate(slots):
                count = c if i < rel else h
                if bits == 15:
                    fee = F.ceildiv(slot.excluding(min(count, 1)) * H, F.COST)
                else:
                    base = F.ceildiv(H * slot.fee, F.COST)
                    slope = C.U * H * slot.fee // (F.COST * slot.maximum)
                    fee = base - min(7, count, slot.maximum // C.U) * slope
                assert F.ceildiv(slot.excluding(count) * H, F.COST) <= fee <= H
                fees.append(fee)
            sums = [0, 0]
            for mask in range(16):
                if required and not mask & required:
                    continue
                cost = fields[mask*key.length + idx]
                for i, fee in enumerate(fees):
                    if i != rel and mask & ~free & (1 << i):
                        cost *= fee
                    else:
                        cost *= H
                sums[int(not last and mask != required)] += cost
            assert [field(left, idx), field(right, idx)] == [F.ceildiv(x, H**4) for x in sums]


def check_tail(key):
    book, support, forced, hi, lo, a, _ = key
    k, _ = F.limits(book)
    p = (C.BASE-1 if a == k else (a+1)*C.U-1) if support else 0
    raw = C.tail_fast(key, p)
    expect = [0] * key.length
    for c, h, tag, terms in F.tail(book, support, forced, hi, lo):
        expect[key.index(c, h, tag)] += sum(v * max(0, p-c*C.U)**m for m, v in terms)
    for i, x in enumerate(expect):
        bound = F.ceildiv(x * C.DEN, F.MASS)
        assert bound <= field(raw, i) <= bound + 18
    assert raw >> (C.WIDTH * len(expect)) == 0


def check():
    guard_check()
    cores, tails = catalog()
    for key in sorted(cores):
        raw, fields = check_core(key)
        for bits in (15, 20):
            check_fold(key, raw, fields, bits)
    for key in sorted(tails):
        check_tail(key)
    print("Core fields", sum(key.length * 16 for key in cores),
          "tail fields", sum(key.length for key in tails))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=int, choices=range(4))
    parser.add_argument("--profile", choices=C.PROFILES, default="binary", help="profile for --audit")
    parser.add_argument("--no-reference", action="store_true", help="omit original ceilings in --audit")
    arg = parser.parse_args()
    if arg.audit is None:
        check()
    else:
        audit(arg.audit, C.PROFILES[arg.profile], not arg.no_reference)
