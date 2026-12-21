"""Generate integer counter fees for a specified packed readCount seed.

The default recurrence is Six.CounterWide.run. --exact retains the signed
mode calculation for all n <= 5 to measure the effect of the relaxation.
Only the Lean checks certify candidate words.
"""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import product
from math import perm
from pathlib import Path

src = Path(__file__).resolve().parents[1] / "src"


def fee(a, h, s):
    z = (a >> (48 * (2 * s + h))) % 2**48
    return (z % 2**35) << (z >> 35)


def encode(f):
    a = 0
    for h in (0, 1):
        for k, v in enumerate(f[h]):
            # SixCounter.compress keeps 34 significant bits plus a carry bit.
            t = max(v.bit_length() - 34, 0)
            if t >= 8192 or v != (v >> t) << t:
                raise ValueError("fee does not fit the 35+13 bit readCount field")
            a += ((t << 35) + (v >> t)) << (48 * (2 * k + h))
    return a


def load(word, q):
    return [[fee(word, h, k) for k in range(q + 1)] for h in (0, 1)]


@cache
def broad(u, b, e, l, i, omit_empty=False):
    """The broad coefficient is independent of the outgoing bit when seen is true."""
    r = 255 if b <= 1 else 1445
    R = 2**768
    start = {16: 3, 32: 2, 64: 1}[u] if b == 1 else (4 if b == 0 else 0)
    t = 0
    for tail in product(range(2), repeat=3):
        m = (i, *tail)
        if (omit_empty and not any(m)) or any(m[:start]):
            continue
        lo = 2 * sum(m[:2])
        hi = 2 * sum(m[2:])
        if lo > e or hi > l:
            continue

        def g(v):
            p = [
                r * (32 * (not v) + c + d * R)
                for c, d in [(30, 2), (28, 4), (24, 8), (16, 16)]
            ]
            low = sum(p[start:2])
            high = sum(p[max(2, start) :])
            z = r * perm(e, lo) * perm(l, hi) * low ** (e - lo) * high ** (l - hi)
            for a, x in zip(m, p):
                z *= 128 * r * (16 * r + x) if a else 2
            return z

        x, y = g(0), g(1)
        t += x + y if any(m) else 4 * (x + y)
    return t


def denominator(u, b):
    if b <= 2:
        return 4096 * (u - 1)
    if b == 3:
        return 8192 * (u - 1)
    if b == 4:
        return 131072 * (u - 1)
    return 4096


def coefficients(u, b, q, k, y):
    """Arrival polynomial on the reduced window with y yellow slots."""
    z = q - k - y
    d = denominator(u, b) // 4096
    poly = {(0, 0): 1}

    def times(a, c):
        new = poly.copy()
        for (e, l), v in poly.items():
            for key, m in [((e + 1, l), a), ((e, l + 1), c)]:
                if m:
                    new[key] = new.get(key, 0) + m * v
        poly.update(new)

    for n, isY in [(y, True), (z, False)]:
        for j in range(n):
            color = 4 if j == 0 else 2 if j == 1 else 1
            times(
                2 * color * d if not isY or color == 4 else 0,
                2 * color * d if isY else 2 * d,
            )
    return poly


R = 2**512


@cache
def catalogue(b):
    cap, radix, name = (6, 255, "second") if b == 1 else (8, 1445, "middle")
    if b == 0:
        cap, radix, name = 7, 255, "top"
    # Each of the four coordinates may be replaced by the sentinel.
    p = int(
        (src / "Alias29Alphabet.lean")
        .read_text()
        .split(f"def {name} : Nat := ")[1]
        .splitlines()[0],
        16,
    )
    mass = Counter()
    for i in range(radix):
        for v in product(*[(p >> (16 * i + 4 * j) & 15, cap + 1) for j in range(4)]):
            mass[v] += 1
    top = (cap + 1,) * 4

    @cache
    def count(key):
        if min(key) == 0:
            return 0
        return sum(
            mass[t]
            for t in mass
            if max(t) <= cap and all(x < y for x, y in zip(t, key))
        )

    rows = []
    for v, m in mass.items():
        r = tuple(t > cap for t in v)
        center = R * count(v) + sum(
            (8 >> j) * count(v[:j] + top[j:]) for j in range(4) if r[j]
        )
        a = []
        for j in range(4):
            fee = (16 * radix if r[j] else 0) + (2 << j) * R * count(
                top[: j + 1] + v[j + 1 :]
            )
            fee += sum(
                (16 >> (h - j)) * count(top[: j + 1] + v[j + 1 : h] + top[h:])
                for h in range(j + 1, 4)
                if r[h]
            )
            a.append((fee + 32 * count(top[:j] + v[j : j + 1] + top[j + 1 :]), fee))
        rows.append((r, m, center, a))
    return radix, rows


@cache
def evaluate(u, b, e, l, maxk):
    start = {16: 3, 32: 2, 64: 1}[u] if b == 1 else (4 if b == 0 else 0)
    radix, rows = catalogue(b)
    output = [[[0] * (maxk + 1) for o in range(2)] for i in range(2)]
    for r, m, center, fees0 in rows:
        base = [[0, 0], [0, 0]]
        for mask in product(range(2), repeat=4):
            if any(mask[:start]) or any(a and b for a, b in zip(mask[1:], r)):
                continue
            low = 2 * sum(mask[:2])
            high = 2 * sum(mask[2:])
            if low > e or high > l:
                continue
            s = perm(e, low) * perm(l, high) * m * (1 if any(mask) else 4)
            if (3 - sum(mask[1:]) - sum(r[:3])) % 2:
                s = -s
            v = 0
            for values in zip(*fees0):
                z = sum(values[start:2]) ** (e - low) * sum(
                    values[max(start, 2) :]
                ) ** (l - high)
                for a, x in zip(mask, values):
                    z *= 128 * radix * (16 * radix + x) if a else 2
                v += z
            base[mask[0]][0] += s * v * (1 if r[3] else -1)
            if not r[3]:
                base[mask[0]][1] += s * v
        for i, o in product(range(2), repeat=2):
            cost = base[i][o]
            if cost == 0:
                continue
            for k in range(maxk + 1):
                output[i][o][k] += cost
                cost *= center
    for row in output:
        for column in row:
            for k, packed in enumerate(column):
                assert 0 <= packed < R ** (k + e + l + 1)
    return output


@cache
def center(b, k):
    return ((255 if b <= 1 else 1445) * (15 + 2**768)) ** k


@cache
def row(u, b, k, e, l, i, exact):
    n = e + l
    if n <= 5 and (exact or k + n <= 6):
        data = evaluate(u, b, e, l, (28 if exact else 6) - n)[i]
        return tuple(
            tuple((data[o][k] >> (512 * s)) & (R - 1) for s in range(k + n + 1))
            for o in (0, 1)
        )
    v = broad(u, b, e, l, i) * center(b, k)
    cols = tuple((v >> (768 * s)) & (2**768 - 1) for s in range(k + n + 1))
    return cols, cols


def ru(v, bits):
    """Round upwards to a fixed number of significant bits."""
    d = max(0, v.bit_length() - bits)
    return ((v + (1 << d) - 1) >> d) << d


def step(u, b, q, f, exact=False, bits=34):
    # At b >= 2 every width uses the middle alphabet and all four positions.
    a, c = (u, 1) if b == 1 else (16, 2)
    den = denominator(u, b)
    rx = 16 * (255 if b <= 1 else 1445)
    out = [[], []]
    chosen = [[], []]
    for k in range(q + 1):
        p = [coefficients(u, b, q, k, y) for y in range(min(2, q - k) + 1)]
        for i in range(2):
            totals = [0] * len(p)
            for n in range(q - k + 1):
                for e in range(n + 1):
                    l = n - e
                    mat = row(a, c, k, e, l, i, exact)
                    dot = sum(sum(v * w for v, w in zip(x, y)) for x, y in zip(mat, f))
                    cost = dot * den ** (q - n) * rx ** (q - k - n)
                    for j, v in enumerate(p):
                        totals[j] += cost * v.get((e, l), 0)
            out[i].append(ru(max(totals), bits))
            chosen[i].append(totals.index(max(totals)))
    return out, chosen


def roll(u, q, f, exact=False, bits=34):
    rows = [f]
    picks = []
    for b in range(6, 0, -1):
        f, c = step(u, b, q, f, exact, bits)
        rows.append(f)
        picks.append(c)
    return rows, picks


def words(u, q, seed, exact=False):
    if not (6 <= q <= 28 and u in (16, 32, 64)):
        raise ValueError("invalid load or width")
    if seed < 0 or seed.bit_length() > 96 * (q + 1):
        raise ValueError("seed outside readCount layout")
    rows, _ = roll(u, q, load(seed, q), exact)
    return [seed] + [encode(f) for f in rows[1:]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("load", type=int)
    parser.add_argument("seed", type=lambda x: int(x, 0))
    parser.add_argument("--exact", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(
            [hex(x) for x in words(args.width, args.load, args.seed, args.exact)]
        )
    )
