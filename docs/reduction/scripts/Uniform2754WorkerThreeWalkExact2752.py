"""Cross-check the refined natural Walk by two exact evaluations at loads 6 to 9.

The forward sweep uses factored menu prices. The backward recurrence uses
individual prescriptions and the original menu dot products. They share the
prefix, rank and menu data. Both charge the refined admission polynomial.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import gc
from hashlib import sha256
from math import ceil, comb, factorial, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenu as menu
import Uniform2754WorkerThreeMenuRank as last
import Uniform2754WorkerThreeMenuRows as rows
import Uniform2754WorkerThreeSixEntry as entry
import Uniform2754WorkerThreeSixFlow as flow
from Uniform2754WorkerThreeSixInputs import G, WIDTHS, deck, scale, weight
import Uniform2754WorkerThreeSixPrefix as pre
import Uniform2754WorkerThreeSixRank as rank
import Uniform2754WorkerThreeWalk as walk
from Uniform2754WorkerThreeWalkBill2752 import UPPER, UNIT, width_price
import Uniform2754WorkerThreeWalkFees as fees


@cache
def refined(u, b, n, y, z, ty, tz, q, bits):
    """Incoming digits for Paired.Duty.RefinedGate, including its trim."""
    den, num = scale(u, b)
    unit = den // 2048
    E = 1 << bits
    H = E ** (q + 1)
    assert 0 <= num <= unit and (1 + 8 * unit) ** q < E
    assert y + z <= n <= q and (y or not ty) and (z or not tz)

    def palette(tag, count, part):
        if tag == 3:
            return part(4) * part(1) ** (count - 1)
        return flow.palette(tag, count, part)

    yrow = palette(ty, y, lambda a: 1 + unit * a * (H + (E if a == 4 else 0)))
    zrow = palette(tz, z, lambda a: 1 + unit * (a * E + H))
    return yrow * zrow * (1 + num * (E + H)) ** (n - y - z)


def unpack(q, n, packed, bits):
    mask = (1 << bits) - 1
    for late in range(n + 1):
        for early in range(n - late + 1):
            g = (packed >> (bits * (early + (q + 1) * late))) & mask
            if g:
                yield early, late, g


def additions(q, u, b, prescription, ordinary, factor):
    """Group by the surviving age and tag before the rank contraction."""
    entries = Counter()

    @cache
    def tickets(n, y, z, ty, tz):
        digits = refined(u, b, n, y, z, ty, tz, q, 16 * q)
        return tuple(unpack(q, n, digits, 16 * q))

    for (flag, k, x, y, z, tx, ty, tz), mass in ordinary.items():
        n = q - k - x
        for e, l, g in tickets(n, y, z, ty, tz):
            rem = min(y, n - e - l)
            entries[k, x, tx, rem, ty if rem else 0, e, l, 1 + flag] += mass * g
    for k, x, y, tx, ty, digits, bits in flow.young(u, b, prescription, q):
        n = q - k - x
        for e, l, g in unpack(q, n, digits, bits):
            rem = min(y, n - e - l)
            entries[k, x, tx, rem, ty if rem else 0, e, l, 0] += g * factor
    return entries


@cache
def base(q, u, b, k, r):
    den, _ = scale(u, b)
    return den ** (q - r) * (4080 if b == 1 else 23120) ** (q - k - r)


def move(q, u, b, entries):
    nxt = Counter()
    a = rank.kind(u, b)
    for (k, x, tx, rem, tr, e, l, mode), z in entries.items():
        cost = z * base(q, u, b, k, e + l)
        for h, s, t, w in walk.terms(a, k, e, l, int(mode == 2), mode > 0):
            nxt[h, s, k + e + l - s, x, rem, t, tx, tr] += cost * w
    return nxt


def forward(q, u, end, radix=1):
    """Return one width numerator. Optional radix tags each start by its stage."""
    ordinary = Counter()
    start = deck(u, 1, q)
    steps = []
    prefixes = iter(pre.streams(u, q))
    for b in range(1, 7):
        factor, r = divmod(start, deck(u, b, q))
        assert not r
        entries = additions(q, u, b, next(prefixes), ordinary, factor * radix ** (7 - b))
        ordinary = move(q, u, b, entries)
        steps.append((len(entries), len(ordinary)))
    factor, r = divmod(start, deck(u, 7, q))
    assert not r
    z = sum(v * end(2, *k) for k, v in next(prefixes).items()) * factor
    z += sum(v * end(*k) for k, v in ordinary.items())
    return z, steps


@cache
def poly(low, high):
    """Coefficients of (2048+X)^low (2048+8X)^high in ascending order."""
    p = [1]
    for w in [1] * low + [8] * high:
        p = [2048 * x + w * y for x, y in zip(p + [0], [0] + p)]
    return p


def prices(q):
    """Tabulate 2048^j times the hot shifts of the terminal price at j."""
    data = menu.table(q)
    columns = {}
    for j in range(7):
        a = [data[j, i] if j < 6 else int(i == 0) * menu.DEN for i in range(q - j + 1)]
        a = [z << (11 * j) for z in a]
        for on in range(j, q + 1):
            columns[on, j] = a
            a = [2048 * x + 8 * y for x, y in zip(a, a[1:])]

    @cache
    def right(s, p, t):
        out = {}
        for (v, j), x in last.rank(s, p, t).items():
            col = columns[s + p, min(j, 6)]
            line = out.setdefault(v, [0] * len(col))
            for i, a in enumerate(col):
                line[i] += x * a
        return out

    return right


def product_slice(a, b, start, size):
    """Read consecutive coefficients of a product at a carry-free radix."""
    assert min(a) >= 0 and min(b) >= 0
    bits = max(1, (sum(a) * sum(b)).bit_length())
    first = sum(x << (bits * i) for i, x in enumerate(a))
    second = sum(x << (bits * i) for i, x in enumerate(b))
    word = first * second >> (bits * start)
    return [(word >> (bits * i)) % (1 << bits) for i in range(size)]


def binomial(row):
    """Return all lower binomial transforms in one product."""
    n = len(row) - 1
    fact = factorial(n)
    scale = [fact // factorial(i) for i in range(n + 1)]
    a = [row[i] * scale[i] for i in range(n + 1)]
    result = []
    for i, x in enumerate(product_slice(a, scale, 0, n + 1)):
        value, rem = divmod(x, scale[i] * fact)
        assert not rem
        result.append(value)
    return result


def all_shifts(row):
    """Dot the row with all low and hot bases using two binomial transforms."""
    n = len(row) - 1
    x = binomial([row[n - i] << (11 * i) for i in range(n + 1)])
    return binomial([7**j * x[n - j] for j in range(n + 1)])


def tariffs(q, *, check_products=False):
    minimum = 2 if q <= 7 else int(q <= 19)
    right = prices(q)
    denominator = last.Q * menu.DEN << (95 * q)

    @cache
    def tickets(c, r, d, m, v, limit):
        out = defaultdict(list)
        for big in range(1 + int(q > 12)):
            front = rows.front(q, d, c, r, m, big)
            rear = rows.rear(q, v, limit, 4 if r else 2, big)
            for degree, terms in menu.sparse(q, c, front, rear, minimum, big).items():
                out[degree].extend(terms)
        return out

    @cache
    def left(c, r, d, m, s, v, limit, degree):
        a = c - s
        out = [0] * (degree + a + 1)
        for fresh, y, x in tickets(c, r, d, m, v, limit)[degree]:
            if fresh <= a:
                w = x * perm(a, fresh)
                for i, z in enumerate(poly(0, a - fresh)):
                    out[y + i] += w * z
        return [(i, x) for i, x in enumerate(out) if x]

    @cache
    def vector(c, r, d, m, s, p, t, degree):
        on = s + p
        limit = on if on <= 5 else min(q, 10 if on <= 10 else 11)
        length = q - c - p - degree
        price = [0] * (length + 1)
        packed = [0] * (length + 1)
        for v, rhs in right(s, p, t).items():
            terms = left(c, r, d, m, s, v, limit if v in (4, 8) else 0, degree)
            if check_products and terms:
                last_index = degree + c - s
                rev = [0] * (last_index + 1)
                for i, x in terms:
                    rev[last_index - i] = x
                for j, z in enumerate(product_slice(rev, rhs, last_index, length + 1)):
                    packed[j] += z
            for i, x in terms:
                for j in range(length + 1):
                    price[j] += x * rhs[i + j]
        if check_products:
            assert packed == price
            shifts = all_shifts(packed)
        vals = []
        for young in range(length + 1):
            basis = poly(length - young, young)
            z = sum(x * y for x, y in zip(price, basis, strict=True))
            if check_products:
                assert z == shifts[young]
            vals.append((z * G * factorial(degree) + denominator - 1) // denominator)
        return vals

    return tickets, vector


def tariff_check(q):
    """Compare factored and original menu dots across degree and count boundaries."""
    ticket, vector = tariffs(q, check_products=True)
    minimum = int(q <= 19)
    scale = menu.divisor(q)
    count = positive = 0
    for c, r, d, m, s, p, t in (
        (0, 0, 0, 1, 0, 0, 0),
        (2, 1, 1, 2, 1, 0, 0),
        (4, 1, 2, 4, 2, 3, 1),
        (6, 0, 0, 3, 6, 0, 0),
        (6, 1, 3, 8, 2, 8, 2),
        (6, 1, 3, 8, 2, 9, 2),
    ):
        on = s + p
        limit = on if on <= 5 else min(q, 10 if on <= 10 else 11)
        top = q - c - p
        for degree in sorted({minimum, 2, 12, 13, top}):
            if not minimum <= degree <= top:
                continue
            got = vector(c, r, d, m, s, p, t, degree)
            assert len(got) == top - degree + 1
            for z, actual in enumerate(got):
                recent = c + p + z
                value = 0
                for (v, j), rank_value in last.rank(s, p, t).items():
                    key = limit if v in (4, 8) else 0
                    rows = ticket(c, r, d, m, v, key)[degree]
                    value += rank_value * menu.dot_product(q, c - s, recent, degree, j, rows)
                assert actual == -(-(G * value) // scale)
                count += 1
                positive += actual > 0
    print("tariffs", q, count, "positive", positive, flush=True)


def charges(q):
    """Return the common terminal function for the three widths."""
    minimum = 2 if q <= 7 else int(q <= 19)
    for d in range(4):
        for c in range(q + 1):
            for mu in range(min(8, c) + 1):
                for big in range(1 + int(q > 12)):
                    row = rows.first(q, d, c, mu, big)
                    assert all(n >= minimum and a == 0 for n, a, h in row)
    _, vector = tariffs(q)

    @cache
    def hot(c, r, d, m, s, x, tx):
        n = q - c - x
        out = Counter()
        for (t, h, quiet), unit in fees.hot(x, tx).items():
            late = t if quiet else max(0, t - 1)
            rem = x - t - h
            for u in range(min(n, 25 - t) + 1):
                for l in range(max(0, minimum - h), n - u + 1):
                    out[u, l] += unit * vector(c, r, d, m, s, u + t, late, l + h)[rem]
        return out

    @cache
    def joined(k, e, l, off, x, tx):
        parts = Counter(), Counter()
        for (r, d, m, s), z in fees.selected(k, e, l, off).items():
            dst = parts[d <= 1]
            for i, w in hot(k + e + l, r, d, m, s, x, tx).items():
                if w:
                    dst[i] += z * w
        return parts

    @cache
    def end(flag, k, x, y, z, tx, ty, tz):
        n = q - k - x
        total = 0
        packed = refined(16, 7, n, y, z, ty, tz, q, 16 * q)
        for e, l, g in unpack(q, n, packed, 16 * q):
            if k + e + l > q - minimum:
                continue
            val = 0
            for use, part in enumerate(joined(k, e, l, flag, x, tx)):
                if part:
                    cold = fees.cold(n - e - l, y, z if use else 0, ty, tz if use else 0)
                    val += sum(v * cold[i] for i, v in part.items())
            total += g * base(q, 16, 7, k, e + l) * val
        return total

    return end


@cache
def literal(q, u, b, n, y, z, ty, tz):
    """Expand individual slots after erasing tag three, then trim doubles."""
    den, num = scale(u, b)
    unit = den // 4096
    factors = [(num, num)] * (n - y - z)
    for count, tag, age in ((y, ty, 2), (z, tz, 3)):
        before = 2 if tag == 3 else tag
        for j in range(count):
            badge = 4 if j == 0 and before == 2 else 2 if j < before else 1
            if tag == 3 and badge == 2:
                badge = 1
            early = 2 * badge if age == 3 or badge == 4 else 0
            late = 2 * badge if age == 2 else 2
            factors.append((unit * early, unit * late))
    assert len(factors) == n
    row = Counter({(0, 0): 1})
    for a, b1 in factors:
        nxt = row.copy()
        for (e, l), value in row.items():
            if a:
                nxt[e + 1, l] += a * value
            if b1:
                nxt[e, l + 1] += b1 * value
        row = nxt
    return tuple((e, l, x) for (e, l), x in row.items())


def backward(q, u, minimum, collect):
    """Evaluate every start separately, with unpooled prefix prescriptions."""
    @cache
    def cost(b, flag, k, x, y, z, tx, ty, tz):
        n = q - k - x
        den, _ = scale(u, b)
        value = 0
        for e, l, g in literal(q, u, b, n, y, z, ty, tz):
            c = k + e + l
            if b == 7:
                if c > q - minimum:
                    continue
                suffix = collect(k, e, l, flag, x, y, z, tx, ty, tz)
            else:
                rem = min(y, n - e - l)
                moves = walk.terms(rank.kind(u, b), k, e, l, int(flag == 1), flag != 2)
                suffix = sum(w * cost(b + 1, h, s, c - s, x, rem, t, tx, ty if rem else 0)
                             for h, s, t, w in moves)
            value += g * den ** (q - e - l) * (4080 if b < 2 else 23120) ** (q - c) * suffix
        return value

    root = sum(comb(q, k) * (u - 1) ** (q - k) * cost(0, 2, k, 0, 0, 0, 0, 0, 0)
               for k in range(q + 1))
    assert root == 0
    bills = [Fraction(root, u**q * deck(u, 0, q))]
    for b, packet in enumerate(pre.streams(u, q), 1):
        mass = sum(w * cost(b, 2, *state) for state, w in packet.items())
        bills.append(Fraction(mass, pre.D * deck(u, b, q)))
    cost.cache_clear()
    assert len(bills) == 8
    return [weight(u, q) * v for v in reversed(bills)]


def six_counters():
    """Recheck the separate Six certificate with the refined admission rule."""
    best = Counter()
    seeds = steps = 0
    for k, x, y, z, ty, tz, flag in flow.windows():
        total = 0
        for e, l, coeff in literal(6, 16, 7, 6 - k - x, y, z, ty, tz):
            if k + e + l <= 4:
                price = entry.collect(k, e, l, flag)
                total += coeff * 4096 ** (6 - e - l) * 23120 ** (6 - k - e - l) * price
        assert total <= flow.entry(flow.bank(16)[0], flag, k)
        seeds += 4 if x else 1
        for u in WIDTHS:
            for b in range(1, 7):
                digits = refined(u, b, 6 - k - x, y, z, ty, tz, 6, 112)
                rows = literal(6, u, b, 6 - k - x, y, z, ty, tz)
                assert digits == sum(w << (112 * (e + 7 * l)) for e, l, w in rows)
                value = flow.price(u, b, k, x, flag, 1, digits, 6 - b, 112)
                assert value <= flow.entry(flow.bank(u)[7 - b], flag, k)
                key = u, b, k, flag
                best[key] = max(best[key], value)
                steps += 1
    assert (seeds, steps, len(best)) == (8358, 57456, 252)
    for (u, b, k, flag), value in best.items():
        assert flow.up34(value) == flow.entry(flow.bank(u)[7 - b], flag, k)
    print("Six seed, step and column checks", seeds, steps, len(best), flush=True)


DIGESTS = {
    6: "f5961d43910272607056850ea73a52b04a0937518f9c2393e68bb838c9db0f1d",
    7: "58646f460fecba1407e4cb37183333ca957722405b9c2959a461604273328987",
    8: "c3c132f2b6c0c9ce8af30ae88c923d450fd77a70e821a655ef81adfec1da19af",
    9: "252bb5d22f85b9014b7c9b94b4f7afaa1305d850809b98d32ec3c550c3028976",
}


def check(q):
    if q == 6:
        six_counters()
    end = charges(q)
    minimum, collect = fees.terminal_fees(q)
    digest = sha256()
    for u, pair in zip(WIDTHS, UPPER[q], strict=True):
        expected = backward(q, u, minimum, collect)
        mass, steps = forward(q, u, end)
        m, e = pair
        assert 0 < mass <= m << e
        radix = 1 << mass.bit_length()
        tagged, sizes = forward(q, u, end, radix)
        assert sizes == steps
        price = weight(u, q) / (pre.D * deck(u, 1, q))
        assert mass * price == sum(expected)
        assert ceil(UNIT * sum(expected)) <= ceil(width_price(q, u, pair))
        for p, bill in enumerate(expected):
            tagged, digit = divmod(tagged, radix)
            assert digit * price == bill, (q, u, p)
            digest.update(f"{q} {u} {p} {bill.numerator:x} {bill.denominator:x}\n".encode("ascii"))
        assert not tagged
        print("width", q, u, ceil(UNIT * sum(expected)), "entries and states", steps, flush=True)
    assert digest.hexdigest() == DIGESTS[q]
    print("24 stage prices", q, digest.hexdigest(), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--load", type=int, choices=range(6, 10))
    mode.add_argument("--tariffs", action="store_true", help="sample larger loads instead")
    args = parser.parse_args()
    if args.tariffs:
        for q in (13, 20, 28):
            tariff_check(q)
            gc.collect()
        return
    for q in ([args.load] if args.load else range(6, 10)):
        check(q)
        literal.cache_clear()
        refined.cache_clear()
        gc.collect()


if __name__ == "__main__":
    main()
