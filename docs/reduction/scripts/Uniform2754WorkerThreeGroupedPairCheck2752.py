"""Cross-check grouped ceilings with separate widths and an unpacked final sum."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb, lcm, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGroupedPair2752 as pair
import Uniform2754WorkerThreeRetainSat2752 as sat
from Uniform2754WorkerThreeSixInputs import WIDTHS, weight


def check_last():
    """Check that t=0 attains every peak and compare the pulse sums."""
    # Separate winners detect a swapped peak and sum. Half ticks detect early rounding.
    tick = 1 << (468 - 8)
    sample = [(6, 1, t, {(0, 6+t): tick, (1, 6+t): tick // 2}) for t in (0, 1)]
    assert sat.last_charges(sample)[7, 1, 6][:2] == [2, 1]

    first = {}
    checks = 0

    def ranks():
        nonlocal checks
        for j, b, t, data in sat.last.all_ranks(sat.LIMIT):
            if b > 25:
                continue
            if t == 0:
                first[j, b] = data
            else:
                for v in range(16):
                    for c in range(j + b + 1):
                        assert data[v, c] <= first[j, b][v, c], (j, b, t, v, c)
                        checks += 1
            yield j, b, t, data

    charges = sat.last_charges(ranks())
    rows = 0
    for (j, b), data in first.items():
        h = j + b
        rows += 16 * (h + 1)
        for v in range(16):
            for c in range(min(h, 6) + 1):
                z = data[v, c] if c < 6 else sum(data[v, i] for i in range(6, h + 1))
                x = charges.get((h, b, c), (0,) * 16)[v]
                assert x == -(-z // (1 << (468 - 8*b)))
    assert (rows, checks) == (134160, 1372800)
    print("last outputs", rows, "comparisons", checks)


def separate(q, root, enter, tags):
    """Leave the full free power on the first state and divide it out at step two."""
    denom = lcm(*(weight(u, q).denominator for u in WIDTHS))
    out = Counter()
    for u in WIDTHS:
        start = Counter()
        mult = int(weight(u, q) * (denom * (64 // u) ** q))
        for lit in range(1, q + 1):
            free = q - lit
            for n in range(min(free, 25) + 1):
                mass = mult * comb(q, lit) * comb(free, n) * (u - 1) ** (free - n) * u**n
                for a in range(lit + 1):
                    for m in range(1 + min(1, lit - a)):
                        x = root[lit, a, m] * mass << (200 - 8 * n)
                        for k in range(a + n + 1):
                            for f, z in enumerate(enter[u, a + n, n, k]):
                                if x and z:
                                    start[k, a + n - k, lit - a, f, m] += x * z
        for (k, i, g, f, m), v in start.items():
            free = q - k - i - g
            for n in range(min(25, free + g) + 1):
                for t in range(max(0, n - free), min(g, n) + 1):
                    e = n - t
                    z, rem = divmod(v * comb(free, e) * u**e, (u - 1) ** e)
                    assert rem == 0
                    for r in range(max(0, t + m - g), min(t, m) + 1):
                        x = z * comb(m, r) * comb(g - m, t - r) << (t + r + 200 - 8 * n)
                        for j in range(k + n + 1):
                            for mark, y in enumerate(tags[k + n, n, t, j]):
                                if y:
                                    out[j, k + n - j, i, g - t, mark, f, m - r] += x * y
    unit = denom * 64**q * 2**500 * (2**232) ** 2
    return {key: -(-(z << 32) // unit) for key, z in out.items()}


def plain_check(q):
    """Get the empty fee a second way, through the ordinary overlap."""
    books = [sat.prepare(q, flag, nonempty=True) for flag in range(1 + int(q > 12))]
    unit = [{(0, 0): [(0, 1)]} for _ in books]
    for _, rear in books:
        assert rear[0] == {(0, 0, 0): 1}
        assert not rear[-1].get((0, 0, 0), 0)
    for k in range(q + 1):
        front = [f[k, 0] for f, _ in books]
        plain = pair.plain(q, k, front)
        rows = pair.price_rows(pair.left_sums(q, k, front), unit)
        assert all(s == 0 for s, p in rows)
        assert all(rows.get((0, p), 0) == x for p, x in plain.items())


def direct(q, charge, last, table, columns, panels):
    """Expand all operators by binomial coefficients. Use one scalar per price index."""
    price = {}
    for c in range(min(q, 6) + 1):
        for i in range(q - c + 1):
            price[c, i] = -(-(table[c][i] << 74) // (sat.moments.DEN << (8 * i)))

    @cache
    def slots(low, medium):
        row = [0] * (low + medium + 1)
        for i in range(low + 1):
            for j in range(medium + 1):
                z = comb(low, i) * comb(medium, j)
                row[i + j] += z * 4**j * 8 ** (low + medium - i - j)
        return row

    @cache
    def hot(h, b, v):
        row = [0] * (q - h + 1)
        for c in range(min(h, 6) + 1):
            z = last.get((h, b, c))
            if z:
                scale = (sum(z[1:]) if v == 16 else z[v]) * 8**h
                for t in range(q - h + 1):
                    row[t] += scale * sum(comb(h - c, i) * price[c, i + t]
                                          for i in range(h - c + 1))
        return row

    total = 0
    for k, charges, empty in panels:
        for j in range(k + 1):
            a = k - j

            @cache
            def menu(m, key, p):
                row = [0] * (a + p + 1)
                for s in range(a + 1):
                    if m == key == 0:
                        word = 0 if s else empty[p]
                    else:
                        word = charges[m, key].get((s, p), 0)
                    scale = perm(a, s) * 4 ** (a - s)
                    for i in range(p + s + 1):
                        word, z = divmod(word, 2**512)
                        if z:
                            for t, w in enumerate(slots(0, a - s)):
                                row[i + t] += scale * z * w
                    assert not word
                return row

            for d in range(q - k + 1):
                length = q - k - d
                left = {}
                for m in range(16 if k < 5 else 1):
                    row = [0] * (length + 1)
                    for l in range(length + 1):
                        v = 0
                        for n in range(min(k, 25) + 1):
                            z = charge[k, n, j]
                            value = z[m] if m else sum(z)
                            v += columns.get((k, n, d, l), 0) * value << (200 - 8 * n)
                        for i, x in enumerate(slots(length - l, l)):
                            row[i] += x * -(-v // 2**232)
                    if any(row):
                        left[m] = row
                for b in range(min(25, d) + 1):
                    h = j + b
                    p = d - b
                    value = 0
                    coarse = k >= 5 or h >= 6
                    for m, row in left.items():
                        if (m == 0) != coarse:
                            continue
                        for v in ((0, 16) if coarse else range(16)):
                            right = hot(h, b, v)
                            if not any(right):
                                continue
                            key = -1 if v == 16 else sat.rear_id(v, h)
                            fee = menu(m, key, p)
                            for t, y in enumerate(fee):
                                if y:
                                    value += y * sum(x * right[i + t] for i, x in enumerate(row))
                    exponent = 202 + 8 * b + 2 * a + 3 * q - p
                    total += comb(d, b) * value << (512 - exponent)
            menu.cache_clear()
    return total


def evaluate(q, source, table):
    state = separate(q, *source[:3])
    assert state == pair.first_two(q, *source[:3])
    for num, den in ((31, 30), (481, 480), (1, 1), (1, 1)):
        state = sat.advance(q, state, source[2], num, den)
    plain_check(q)
    columns = pair.grouped(q, state)
    return direct(q, source[3], source[4], table, columns, pair.price_inputs(q))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--load", type=int, choices=range(3, sat.LIMIT + 1))
    mode.add_argument("--last", action="store_true", help="check the last book only")
    args = parser.parse_args()
    if args.last:
        check_last()
        return
    table = sat.terminal_inputs()
    source = sat.books()
    digest = sha256()
    for q in ([args.load] if args.load else range(3, sat.LIMIT + 1)):
        z = evaluate(q, source, table)
        cap = -(-(10**6 * z) // 2**512)
        line = f"{q} {cap} {z:#x}"
        print(line, flush=True)
        digest.update((line + "\n").encode("ascii"))
    if not args.load:
        assert digest.hexdigest() == pair.ROW_DIGEST
        print("rows sha256", digest.hexdigest())


if __name__ == "__main__":
    main()
