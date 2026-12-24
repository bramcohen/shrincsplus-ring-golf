"""Alternative counts and forward contraction for the low-load proof.

The forward test shares the target-word profiles, interval prices and
date rates. It marks the first bracket directly, without subtraction.
"""

import argparse
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations, product
from math import ceil, comb, factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as driver
import Uniform2754WorkerThreeEarlyArcs as arcs
import Uniform2754WorkerThreeEarlyPrices as A
import Uniform2754WorkerThreeEarlySieve as I
import Uniform2754WorkerThreeEarlyWave as wave
import Uniform2754WorkerThreeEarlyWords as CH
from Uniform2754WorkerThreeEarlyWords import guardend


def check_coverage():
    # Compare both recursive windows to flat descendant caps. The former
    # Sites bound also subtracted one at depth zero, before taking the min.
    changed = units = zero = 0
    for q in range(29, 74):
        z = wave.cap(q)
        raw = {s: wave.reach(z, s) for s in range(10, 47)}
        known = wave.known(q)
        u, _, _ = wave.book(q)
        assert all(known[s] == wave.reach(u, s) for s in range(1, 47))
        tight = wave.coverage(q)
        basic = wave.coverage(q, wave_window=True)
        assert len(tight) == len(basic) == 36
        for t in range(36):
            s = t + 10
            leaves = 256 - 2 * (t == 35)
            depth = min(3, 46 - s)
            for caps, cost in ((known, tight[t]), (raw, basic[t])):
                bound = min(
                    (caps[s + h] + q * (2**h - 1)) // 2**h for h in range(depth + 1)
                )
                assert cost == leaves - min(256, bound)
                end = (caps[s + depth] + q * (2**depth - 1)) // 2**depth
                assert cost == leaves - min(256, end)
            assert leaves - tight[t] <= known[s] - 1
            assert tight[t] > 0 and 0 <= basic[t] <= tight[t]
            changed += basic[t] != tight[t]
            units += tight[t] - basic[t]
            zero += basic[t] == 0
    assert (changed, units, zero) == (1361, 30421, 23)
    return changed, units, zero


def check_images():
    # Build the complement from the original marker sites, then apply
    # both physical transitions repeatedly. No interval shifts or bitsets.
    checked = 0
    seen = set()
    for chosen, gap in I.short_sets():
        left = set(range(512))
        for j in chosen:
            _, _, a, x = I.ARCS[j]
            left.difference_update(
                range((2 * x - 1) << (8 - a), (2 * x + 1) << (8 - a))
            )
        assert len(left) == 4 * gap
        holes = I.classify(chosen)[-1]
        assert left == {i for l, r in holes for i in range(4 * l, 4 * r)}
        if holes in seen:
            continue
        seen.add(holes)
        expected = I.images(holes)
        for h in range(1, 7):
            left = {(2 * y + b) % 2049 for y in left for b in (0, 1)}
            if h >= 2:
                assert len(left) == expected[h - 2]
                checked += 1
    return checked


def intervals(h, age):
    unit = 2 ** (h - age - 1)
    return [
        (max(i - unit, 0), min(i + unit, 2**h))
        for i in range(0, 2**h + 1, unit * 2)
    ]


def minimal():
    # Build prefixes in order of increasing RIGHT endpoint. At each
    # extension the last arc must retain at least one unique cell.
    arc = sorted((r, l, a) for a in range(6) for l, r in intervals(7, a))
    assert [(l, r) for r, l, _ in arc] == sorted(
        [(l, r) for l, r, _, _ in I.sites()], key=lambda x: (x[1], x[0])
    )
    out = Counter({(0, 128, -1, -1, 2): 1})
    by_end = defaultdict(Counter)
    for r, l, i in arc:
        # State holds the leftmost unique cell of the last interval.
        extra = Counter({(l, 1, r - l, i if not l else -1, min(i, 2)): 1})
        for end, states in by_end.items():
            if end >= r:
                continue
            add = r - max(l, end)
            start = r - add
            for (p, m, width, left, first), n in states.items():
                if p >= l or (left == 0 and i == 0):
                    continue
                extra[start, m + 1, width + add, left, min(i, first)] += n
        for (start, m, width, left, first), n in extra.items():
            out[m, 128 - width, left, i if r == 128 else -1, first] += n
        by_end[r].update(extra)
    assert out == I.minimal()
    return len(out), sum(out.values())


def reinsert():
    # Keep the original lack of coverage as a countdown and insert
    # one named donor at a time. This avoids extracting powers of
    # the three-term length polynomial used by the primary sieve.
    valid = defaultdict(set)
    state = Counter()
    for (m, g, a, z, f), count in I.minimal().items():
        eta = (a < 0) + (z < 0)
        if (m, g) != (3, 0):
            valid[m, eta].add(g)
        far = max(13, 2 ** (a + 2) - 1)
        near = max(7, 2 ** (z + 1) - 1)
        state[m, eta, g, g, f, z] += count * far * near
    assert {k: sorted(v, reverse=True) for k, v in valid.items()} == I.gaps()
    checked = 0
    for i in range(34):
        single = Counter()
        future = Counter()
        for (m, eta, left, low, f, z), mass in state.items():
            if valid.get((m, eta)) and low <= max(valid[m, eta]):
                single[m, eta, low, f, z] += mass
            if left and m < 33:
                for width, premium in ((4, 63), (8, 31), (16, 15)):
                    future[m + 1, eta, left - 1, max(0, low - width), f, z] += (
                        premium * mass
                    )
        for (m, eta), rows in I.bins(i).items():
            for low, entries in rows:
                for col, v in entries:
                    f, z = divmod(col, 7)
                    assert single.pop((m, eta, low, f, z - 1)) == v
                    checked += 1
        assert not single
        state = future
    return checked


def tails(q, r):
    # For every possible gap, try all lengths of the small list and
    # all counts of prescribed small sites. Check the compressed
    # last bin against the uncompressed binomial sum factors.
    falling = [factorial(r) // factorial(r - m) for m in range(q + 1)]
    count = seen = 0
    configs = {
        (m, g, 4 * g - I.caps(q)[0] // 4 - 4 * eta)
        for (m, eta), gaps in I.gaps().items()
        for g in gaps
        if m > I.MAXM or g > I.MAXG
    }
    configs.update(key for (_, menu), _ in I.menus(q) for key in menu)
    for m, g, c in sorted(configs):
        if m <= q:
            seen += 1
            R = 4 * g
            c = max(c, 0)
            res = I.small(q, r, m, c, g, falling)
            if c > 8 * (q - m):
                assert res is None
                continue
            d = max(1, R * I.T)
            # Exact recurrence, no stopping test and no directed rounding.
            options = []
            x = Q(falling[m], 2048**m)
            multiplier = Q(1)
            for k in range(1 + (c + 7) // 8):
                if k:
                    x *= Q((r - m - k + 1) * 3 * R, 2048 * (c - 8 * (k - 1)))
                    multiplier *= max(1, Q(1024 * k, d))
                options.append((x * multiplier, k, x))
            _, k, value = min(options)
            assert res[:2] == (k, d) and value == Q(res[2], res[3])
            # Explicitly enumerate every l even for a large bin.
            for i in range(m + 1):
                brute = [0] * (1 + max(0, I.CUT - i))
                num = value.numerator * I.SCALE
                den = value.denominator
                for l in range(k + 1):
                    idx = min(l, len(brute) - 1)
                    v = comb(i + l, i) * num
                    brute[idx] = max(brute[idx], -(-v // den))
                    num *= (k - l) * 1024
                    den *= d
                assert brute == I.levels(i, res)
                count += k + 1
    return seen, count


def areas():
    sites = defaultdict(list)
    for age in range(8):
        for l, r in intervals(8, age):
            sites[r - l].append((l, r))
    assert {w: len(v) for w, v in sites.items()} == A.W
    n = 0
    for r, big in sites.items():
        for w, small in sites.items():
            if w >= r:
                continue
            for a, b in big:
                left = sum(not (a <= x and y <= b) for x, y in small)
                assert left <= A.available(w, r)
                n += len(small)
    return n


def multiplicities():
    # Independently enumerate the onto words and all subsets of a
    # labelled site list. Compare the count for a fixed J, rather
    # than a sum over all labelled J of the same type.
    count = 0
    for d in range(5):
        for J, z in A.small(d):
            words = product(range(len(J)), repeat=d)
            direct = sum(prod(J[i] for i in w) for w in words if len(set(w)) == len(J))
            assert direct == z
    sets = {
        k
        for q in range(29, 46)
        for c in set(A.F.coverage(q))
        for k in A.polynomial(q, c)
    }
    for K in sets:
        n = Counter(K)
        price = {}
        for size in range(len(K) + 1):
            for J in combinations(K, size):
                known = Counter(J)
                copies = prod(
                    comb(A.available(w, max(K)), k) * comb(k, known[w])
                    for w, k in n.items()
                )
                choices = prod(
                    comb(A.available(w, max(K)), h) for w, h in known.items()
                )
                assert copies % choices == 0
                price[J] = copies // choices
        assert price == dict(A.parts(K))
        count += len(price)
    return len(sets), count


def check_selection(q, c, Y):
    alpha, h = A.price(q, c, Y)
    # Work in the common denominator WEIGHT * UNIT^4. Compare
    # directly with the rounded charge and the proposed alpha.
    den = A.WEIGHT * A.UNIT**4
    cap = Counter()
    for K, coef in A.polynomial(q, c).items():
        mass = coef * A.UNIT ** (4 - len(K))
        for w in K:
            mass *= Y[2 + A.TYPES.index(w)]
        for J, n in A.parts(K):
            cap[J] += mass * n
    cap[()] += (Y[0] + Y[1]) * A.WEIGHT * A.UNIT**3
    for J, fee in cap.items():
        limit = h * prod(alpha[2 + A.TYPES.index(w)] for w in J)
        assert fee * A.COST * A.ALPHA ** len(J) <= limit * den
    for i in range(2):
        assert Y[i] * A.COST * A.ALPHA <= A.UNIT * h * alpha[i]
    return len(cap) + 2


def check_prices():
    count = 0
    for q in range(29, 46):
        for c in set(A.F.coverage(q)):
            for y in (
                tuple(A.U * (q + 15) for i in range(10)),
                tuple(
                    A.U * (q + 1) + ((11 * c + 71 * q + 319 * i) % 2389)
                    for i in range(10)
                ),
                tuple(A.U if i <= 1 else A.U * (q + 8 * i) for i in range(10)),
            ):
                count += check_selection(q, c, y)
    return count


B = 2048
QTY = 1 << 320
EXP = 600
Z = 1 << EXP
# Even the full unfiltered power has this sum-of-coefficients bound.
assert 2025 * (16 * 2025) ** 18 * (64 * 2025) ** 14 < Z
assert 255 * (16 * 255) ** 33 < Z
EXITS = (1, 2, 3, 5, 8, 13, 20, 33)


@cache
def rank(book, support, forced):
    # Evaluate the integer polynomials at w=2^600. A base-Z digit is
    # a survivor count. Full degrees determine the exit counts.
    n = CH.BOOKS[book][1]
    units = 16 * n
    before = (33, 18, 12, 12)[book]
    after = (18, 12, 12, 12)[book]
    add = int(forced >= 0)
    order = 14 - add if support else 0
    keep = Z ** (after + 1) - 1
    events = []
    for group in CH.profiles(book):
        supply = Counter()
        for v, mult in group.items():
            xs = [v[i + 1] for i in range(4) if support >> i & 1]
            term = (sum(x for x, _ in xs), sum(y for _, y in xs))
            supply[v[0], term, v[forced + 1] if add else (1, 0)] += mult
        rows = [[0] * (order + 1) for _ in range(before + 1)]
        for ((x, y), (a, b), (j, k)), mult in supply.items():
            start = (j + k * Z) * mult
            for row in rows:
                power = start
                for m in range(order + 1):
                    row[m] += power
                    power = (a * power + ((b * power) << EXP)) & keep
                start = (x * start + ((y * start) << EXP)) & keep
        events.append(rows)
    out = [[[] for h in range(after + 1)] for c in range(before + 1)]
    for c, byh in enumerate(out):
        for m in range(order + 1):
            den = n * units ** (c + m + add) * factorial(m) * (2 * B) ** m
            exact = [
                sum(
                    (-1) ** ((j ^ i).bit_count()) * events[j][c][m]
                    for j in range(16)
                    if i & j == i
                )
                for i in range(16)
            ]
            assert min(exact) >= 0 and sum(exact) == events[0][c][m]
            for h, entry in enumerate(byh):
                row = tuple(
                    -(-((v >> (h * EXP)) % (1 << EXP)) * QTY // den) for v in exact
                )
                entry.append(row)
    return out


def check_laws():
    import Uniform2754WorkerThreeEarlyBlocks as D

    checked = 0
    for book, support in ((0, 0), (1, 8), (1, 12), (1, 14), (2, 15), (3, 15)):
        forced_positions = [i for i in range(4) if support >> i & 1] if book < 3 else []
        for f in [-1] + forced_positions:
            original = D.law(book, support, f)
            for x, y in zip(original, rank(book, support, f), strict=True):
                for left, right in zip(x, y, strict=True):
                    for value, row in zip(left, right, strict=True):
                        assert value == sum(
                            t << (D.FIELD * i) for i, t in enumerate(row)
                        )
                        checked += 16
    return checked


@lru_cache(maxsize=2048)
def transitions(book, support, p, forced, lo, hi):
    # Output each (c,h) twice, separating transitions which alone
    # cross the lower cap from those which stay below it.
    cells = []
    for c, byh in enumerate(rank(book, support, forced)):
        for h, bycount in enumerate(byh):
            weights = [[0] * 16, [0] * 16]
            w = 1
            for m, row in enumerate(bycount):
                if m:
                    w *= max(0, p - c - m + 1)
                exits = c + m + int(forced >= 0) - h
                if exits > hi or not w:
                    break
                if exits < 0:
                    assert not any(row)
                    continue
                target = weights[exits > lo]
                for i, x in enumerate(row):
                    target[i] += x * w
            for crossed, mask in enumerate(weights):
                if any(mask):
                    cells.append((c, h, crossed, mask))
    return cells


def cases(v, j):
    events = Counter()
    events[-1, -1] = 128 * v[0]
    for age, mass in enumerate(v[1:]):
        if not mass:
            continue
        for word in product((0, 1), repeat=7):
            bits = word[: age + 1]
            if any(bits):
                events[j + bits.index(1) + 1, -1] += mass
            elif word[6]:
                events[-1, j + age + 1] += mass
            else:
                events[-1, -1] += mass
    return events


def matrix(book, support, p, lo, hi, events, i, j, H):
    # Two positive rank operators. A is the ordinary advance,
    # M the same block with the single word-selected change.
    pay = []
    modified = []
    groups = [[], []]
    for m in range(16):
        slots = {i + t for t in range(4) if m >> t & 1}
        active = any(j < x <= 35 for x in slots)
        if i <= j < i + 4 and j not in slots:
            slots = None
        if slots is None:
            pay.append(0)
            modified.append(0)
            continue
        groups[active].append(m)
        factors = {x: (H[x] if x in slots else A.COST) for x in range(i, i + 4)}
        pay.append(prod(factors.values()))
        modified.append(
            sum(
                events[d, -1] * A.COST * prod(y for x, y in factors.items() if x != d)
                for d in range(i, i + 4)
                if events[d, -1]
            )
        )
    normal = transitions(book, support, p, -1, lo, hi)
    forced = [
        (d, events[-1, d])
        for d in range(i, i + 4)
        if events[-1, d] and support >> (d - i) & 1
    ]
    result = []
    for act, masks in enumerate(groups):
        if not masks:
            continue
        for c, h, hit, x in normal:
            normal_cost = sum(x[m] * pay[m] for m in masks)
            mod_cost = sum(x[m] * modified[m] for m in masks) if any(modified) else 0
            if normal_cost or mod_cost:
                result.append((c, h, act, hit, normal_cost, mod_cost))
        for d, w in forced:
            for c, h, hit, x in transitions(book, support, p, d - i, lo, hi):
                charge = w * sum(x[m] * pay[m] for m in masks)
                if charge:
                    result.append((c, h, act, hit, 0, charge))
    return result


GRID = 1 << 256
DEN = QTY * A.COST**4


def advance(u, q, j, previous, e, prices, front):
    # The first word can modify at most one block. The first
    # component of the vector is still available for that change.
    # The second has already chosen the default or used a change.
    events = cases(front, j)
    first = [comb(q, c) * (u - 1) ** (q - c) * GRID if c <= q else 0 for c in range(34)]
    state = {(0, not previous): (first, [x * events[-1, -1] for x in first])}
    rates, guards, H = prices
    for b in range(11):
        book = (0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3)[b]
        i = b * 4
        after = 18 if not b else 12
        shift = 2 if not b and u == 16 else 0
        lo, hi = (previous + shift, e + shift) if b < 9 else (33, 33)
        cache = {}
        result = {}
        for (f, crossed), (V, Z0) in state.items():
            r = rates[f // 2][i : i + 4]
            support = sum(1 << l for l, x in enumerate(r) if x)
            p = -(-max(r) // A.U)
            if p not in cache:
                cache[p] = matrix(book, support, p, lo, hi, events, i, j, H)
            for c, h, active, hit, x, y in cache[p]:
                tag = (2 * f + active) % 8, crossed or hit
                if tag not in result:
                    result[tag] = ([0] * (1 + after), [0] * (1 + after))
                W, T = result[tag]
                W[h] += x * V[c]
                T[h] += x * Z0[c] + y * V[c]
        state = {
            key: tuple(tuple(-(-x // DEN) for x in r) for r in z)
            for key, z in result.items()
        }
    cost = Q(0)
    for (f, crossed), (_, v) in state.items():
        if crossed:
            cost += sum(x * y for x, y in zip(v, guardend(guards[f // 4]), strict=True))
    return cost / (GRID * u**q * 128 * I.SCALE)


def verify(u, q, trace, *, wave_window=False):
    first = {16: 7, 32: 6, 64: 5}[u]
    total = (
        Q(comb(q, 34), u**34)
        + Q(comb(q, 19), (16 * u) ** 19)
        + Q(10 * comb(q, 13), 2048**13)
        + Q(11 * comb(q, 15), 1024**15)
    )
    for triple in (True, False):
        lo = 0
        for hi in EXITS:
            peak = Q(0)
            for j in range(first - 2 if triple else 0, 26):
                r, ar, g, h, _, _ = A.dated(
                    u, q, hi, j, triple, wave_window=wave_window
                )
                v = I.upper(q, r, max(0, first - j - 1), triple)
                peak += advance(u, q, j, lo, hi, (ar, g, h), v)
            total += peak
            if trace:
                print(
                    "peak",
                    u,
                    q,
                    3 if triple else 4,
                    hi,
                    ceil(peak * (1 << 200) * u**q),
                    flush=True,
                )
            lo = hi
    return ceil(total * driver.weights()[u, q])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--forward", nargs=2, type=int, metavar=("WIDTH", "LOAD"))
    p.add_argument("--wave-window", action="store_true", help="modify the forward test")
    p.add_argument("--coverage", action="store_true", help="only check both windows")
    args = p.parse_args()
    if args.wave_window and not args.forward:
        p.error("--wave-window requires --forward")
    if args.coverage and args.forward:
        p.error("Use --coverage or --forward separately")
    if args.forward:
        u, q = args.forward
        if u not in (16, 32, 64) or not 29 <= q <= 45:
            p.error("Use a supported width and a load in 29 through 45")
        checked = verify(u, q, False, wave_window=args.wave_window)
        replayed = ceil(
            driver.weights()[u, q]
            * driver.low(u, q, False, wave_window=args.wave_window)
        )
        print("forward", u, q, checked, "backward", replayed)
        assert replayed == checked
        return
    print("coverage changes, units, zeros", *check_coverage(), flush=True)
    if args.coverage:
        return
    print("counts", *minimal(), "near", arcs.overlaps(), flush=True)
    print("images", check_images(), flush=True)
    print("reinsertion", reinsert(), flush=True)
    print("containment", areas(), "multiplicities", *multiplicities(), flush=True)
    for q, r in ((29, 33), (34, 40), (45, 81)):
        print("tails", q, r, *tails(q, r), flush=True)
    print("price checks", check_prices(), flush=True)
    print("coefficients", check_laws(), flush=True)


if __name__ == "__main__":
    main()
