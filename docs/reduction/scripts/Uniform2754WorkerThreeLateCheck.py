"""Check the external late plan and tariff files without the producer.

Run with Python 3.11+ and assertions enabled. Inputs are the two text files
from LateProjection.py --export. No generated Python or Lean is executed.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import ceil, comb, factorial, lcm
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"
UNIT = 2**48
TICK = 2**20
ONE = Q(1)


def source(name, digest):
    data = (SRC / (name + ".lean")).read_bytes()
    assert sha256(data).hexdigest() == digest, name
    return data.decode()


@cache
def weight(k, n):
    # Load.commonPrice at index n-1, in ticks including one Load.unitCap.
    bank = source(
        "Alias29Pooled",
        "30b9032d931284a35256bec4acc1c34699e9532284d31876e579ee630c2c3b88",
    )
    (row,) = re.findall(rf"if k = {k} then \[([\d, ]+)\]", bank)
    pool = list(map(int, row.split(",")))
    assert len(pool) == 99 and pool[0] == 0
    lengths = (992, 412)
    deep = (960, 312)
    parts = [(d, n0 - d) for d, n0 in zip(deep, lengths)]
    z1, z3 = (5 * a + 6 * b for a, b in parts)
    zm = 2**18 * z1 * z3 - 36 * (614407 + 512 * 82) - 512 * z1 * 6 * 2
    npos = 2**18 * sum(
        x * y
        for a, x in enumerate(parts[0])
        for b, y in enumerate(parts[1])
        if a + b == k
    )
    common_price = npos * Q(pool[n], 2**200)
    q2 = 2**62 // 255**6
    acc = Q(2**81 * (39 * 135 * 255**3) * 255**12 * (q2 * 4002), 2**256)
    unit_cap = acc * 2**127 * Q((745, 820, 828)[k], 29) / zm
    return common_price * 10**6 * TICK * unit_cap


@cache
def shapes(h):
    """LateCount.join in decreasing right endpoint. Retain digits 0..30."""
    size = 2**h
    radix = 2**112
    assert h**30 < radix
    rows = {}

    def packed(l, r):
        if r == size:
            return 1
        return sum(v for a, v in rows[r] if l < a)

    for r in reversed(range(size)):
        rows[r] = []
        for i in range(h):
            half = 1 << i
            # Half-open interval containing r. Its left end is -half mod 2*half.
            a = r - ((r + half) % (2 * half))
            b = min(size, a + 2 * half)
            assert max(a, 0) <= r < b
            rows[r].append((max(a, 0), radix * (packed(r, b) % radix**30)))
    v = packed(-1, 0)
    assert v < radix**31
    return tuple((v // radix**m) % radix for m in range(31))


@cache
def profiles(n):
    rows = {}
    radix = 2**96
    assert 9**n < radix
    for a, b, c in product(range(n + 1), range(4), range(2)):
        if a < b + c:
            continue
        coefficients = [1]
        packed = 1
        for i in range(n):
            rate = 8 if i < b else 4 if i < b + c else 2 if i < a else 1
            packed *= 1 + rate * radix
            coefficients.append(0)
            for d in reversed(range(1, i + 2)):
                coefficients[d] += rate * coefficients[d - 1]
        assert sum(coefficients) <= 9**n
        assert sum(x * radix**d for d, x in enumerate(coefficients)) == packed
        rows[a, b, c] = coefficients
    return rows


@cache
def charges(j, n):
    h = min(11, 45 - j)
    s = min(10, 43 - j) if j <= 35 else 10
    terms = []
    for group in range(9):
        if j >= 40 or group + 3 <= s:
            continue
        for m in range(3, n + 3):
            d = m - 2 if h == 11 and m >= 12 else m
            if min(8, m - 3) == group and d <= n:
                terms.append((d, shapes(h)[m] * factorial(d) * 2048 ** (n - d)))
    return {p: sum(v * poly[d] for d, v in terms) for p, poly in profiles(n).items()}


def tariff(j, k, n, u, h, z, top, bot, cap, ticks):
    assert bot > 0 and min(u, h, z) >= 4096
    costs = charges(j, n)
    slacks = [
        top * u**a * h**b * z**c - bot * v * 4096 ** (a + b + c)
        for (a, b, c), v in costs.items()
    ]
    assert min(slacks) == 0, ("packedTest or loose envelope", j, k, n)
    # degreeScale, packedScale, packedPrice, packedReceipt.
    w = 16 << k
    d = 2 ** (j + 1)
    assert 2048 * (ceil(Q(w * d, 2049)) - d // 2049) <= (w - 1) * d
    leaf = min(ONE, Q(2 * n, 2 ** min(11, 45 - j)))
    price = weight(k, n) * 2 * leaf / 2048**n * Q(top, bot)
    assert ticks == ceil(price * Q(cap, 2**256)), ("ticks", j, k, n)
    return len(costs)


@cache
def ranks(block):
    text = source(
        "Uniform2754LateWeightedWalk",
        "28702270c07dfea4289e23479ae33febe99d5cdaa7a60eb373d4ca03b50fa849",
    )
    bank = text.split("def prices ", 1)[1].split("def rate ", 1)[0]
    rows = re.findall(r"\[([0-9,]+)\]", bank)
    assert len(rows) == 4
    values = tuple(
        Q(int(x), 65536)
        for x in rows[
            0 if block == 0 else 1 if block == 1 else 2 if block < 8 else 3
        ].split(",")
    )
    assert len(values) == 12
    return values


def point(width, date, distance):
    d = 2**date
    hits = 0 if width * d <= distance else ceil(Q(width * d, 2049)) - d // 2049
    first = ceil(Q(UNIT * hits, (width - 1) * d))
    release = 0 if date < 9 else UNIT // {2049: 2048, 1024: 1024, 1023: 512}[distance]
    return Q(first, UNIT), Q(max(first, release), UNIT)


def field_keys():
    for flag in range(2):
        for k, p in product(range(6), range(2)):
            yield k, p, 0, flag
        for k, run in product(range(1, 4), range(1, 4)):
            yield k, 0, run, flag


def fields(word):
    out = {}
    for key in field_keys():
        word, v = divmod(word, 2**68)
        high, mantissa = divmod(v, 2**53)
        vertex, shift = divmod(high, 256)
        out[key] = (Q(mantissa * 2**shift, 2**160), vertex)
    assert word == 0 and len(out) == 42
    return out


def grid(cells, ratio, crossing):
    @cache
    def V(k, p, run, flag):
        v, _ = cells[min(k, 5), p, run, flag]
        return v * ratio ** max(k - 5, 0) * crossing ** (k + 2 * p)

    return V


def growth(V, phi, prev, ratio):
    shift = 2 * ratio - phi
    assert prev <= shift
    for p, f in product(range(2), repeat=2):
        line = [V(k, p, 0, f) for k in range(11)]
        for _ in range(5):
            line = [(phi * a + b) / 2 for a, b in zip(line, line[1:])]
        assert len(line) == 6 and all(b <= shift * a for a, b in zip(line, line[1:]))


@dataclass(frozen=True)
class Plan:
    j: int
    width: int
    lanes: int
    U: Q
    H: Q
    Z: Q

    @property
    def block(self):
        return self.j - self.j % 4

    @property
    def start(self):
        return self.block - (12 if self.j % 4 < 2 else 8)

    def lines(self, t, L):
        age = t if t < self.start else t - self.start
        for date, distance, limit in (
            (t, 2049, 9),
            (t, 1024, 9),
            (t + 1, 1024, 8),
            (t + 1, 1023, 8),
        ):
            lo, hi = point(self.width, date, distance)
            ret = hi if age >= limit else Q(0)
            if t < self.start:
                yield lo, ret / L
            else:
                yield max(self.U * lo, ret), self.U * hi

    def ticket(self, t):
        i = max(0, t + 12 - self.block) // 4
        if i == 0:
            return 1 + self.Z if self.j % 4 == 0 else ONE
        if i == 1 and self.j != self.block:
            return 1 + self.H
        return self.H

    def samples(self, t, key, V, phi, lines, y):
        """Evaluate Frame.full directly at 0,1,2 without collecting coefficients."""
        k, p, run, f = key
        last = t == self.j
        close = t % 4 == 3
        block = t // 4
        inflation = Q((1003, 1011, 1005)[min(block, 2)], 1000) if last or close else ONE
        discount = self.j <= t + 8 and not f
        rank = ranks(block)

        @cache
        def go(n, pending, extra, fresh, action):
            on = t >= self.start and (extra or (t >= self.block and (k != 0 or fresh)))
            next_flag = False if close else f or on
            price = ONE
            streak = 0
            if action == "old" and 1 <= k <= 3:
                price = rank[4 * (k - 1) + run]
                if n == k:
                    streak = run + 1
            if action in ("join", "leave"):
                price = rank[0]
                if action == "join" and n == 1 and k < 5:
                    streak = 1
            charge = ONE if last else price
            tag = self.ticket(t) if on and not f else ONE
            return (
                charge
                * inflation
                * tag
                * V(n, pending, 0 if close else streak, next_flag)
            )

        values = [Q(0)] * 3
        rates = [[a * (y - x) + b * x for a, b in lines] for x in range(3)]
        modes = (3, 1, 1) if p and discount else (12, 3, 3) if p else (4,)
        for i in range(k + 1):
            if last and i != k:
                continue
            for mode, mult in enumerate(modes):
                n = i + (mode == 2)
                serves = p and mode == 0
                mass = Q(comb(k, i) * mult, 2 ** (k + 2)) * phi ** (k + 2 * p - n)
                idle = Q(0)
                if last or serves or k > 0:
                    action = "old" if last or (not serves and i == k) else "skip"
                    idle = go(n, False, p, False, action)
                if not last:
                    skip = go(n, False, p, True, "skip")
                    near = (phi * skip + go(n + 1, False, p, True, "join")) / 2
                    far = phi * (
                        skip / 2
                        + go(n, False, True, True, "leave") / 2 ** (discount and not p)
                    )
                    pair = go(n, True, p, True, "skip") if i == k else Q(0)
                for x, (a, b, c, d) in enumerate(rates):
                    v = idle if last else idle + a * near + b * far + c * d * pair
                    values[x] += mass * v
        go.cache_clear()
        return values

    def check(self, steps):
        assert self.lanes >= 9 and len(steps) == self.j + 1
        L = prev = ONE

        def V(*_):
            return ONE

        checked = points = 0
        for t in reversed(range(self.j + 1)):
            excess, tail, word = steps[t]
            e, ratio = Q(excess, 65536), Q(tail, 65536)
            phi = L if t < self.start else ONE
            growth(V, phi, prev, ratio)
            cells = fields(word)
            lines = list(self.lines(t, L))
            for key, (v, i) in cells.items():
                k, p, run, flag = key
                if run > t % 4 or (flag and (t <= self.start or t % 4 == 0)):
                    continue
                y = self.lanes - (k + 2 * p)
                assert y >= 2
                q = self.samples(t, key, V, phi, lines, y)
                reserve(q, v, e, y, i)
                checked += 1
                points += y + 1
            L *= 1 + e
            crossing = self.U if t == self.start else ONE
            prev = ratio * crossing
            V = grid(cells, ratio, crossing)
        return V, checked, points


def reserve(samples, v, e, y, i):
    # Newton forward differences of the reserve, with a common denominator.
    seq = [v * (1 + x * e + comb(x, 2) * e**2) - q for x, q in enumerate(samples)]
    scale = lcm(*(q.denominator for q in seq))
    a, b, c = (q.numerator * (scale // q.denominator) for q in seq)
    delta = b - a
    second = c - 2 * b + a

    def at(x):
        return a + x * delta + comb(x, 2) * second

    assert 0 <= i <= y and all(at(x) >= 0 for x in range(y + 1))
    if second > 0:
        assert i == 0 or at(i) <= at(i - 1)
        assert i == y or at(i) <= at(i + 1)


def initial(width, n, V):
    # Mix by adding one lane at a time.
    row = [V(k, 0, 0, 0) for k in range(n + 1)]
    for _ in range(n):
        row = [((width - 1) * a + b) / width for a, b in zip(row, row[1:])]
    return ceil(row[0] * 2**256)


def check(directory):
    prices = {}
    groups = {}
    for line in (
        (directory / "SharedPrices.txt").read_text(encoding="ascii").splitlines()
    ):
        j, k, n, m, u, h, z, top, bot, cap, ticks = map(int, line.split())
        assert (j, k, n) not in prices and n <= m <= 28 and min(top, cap, ticks) >= 0
        prices[j, k, n] = m, u, h, z, top, bot, cap, ticks
        groups.setdefault((j, k, m), []).append(n)
    expected = {
        (j, k, n)
        for j in range(32, 40)
        for k in range(3)
        for n in range(10 if j <= 34 else 9 if j == 35 else 11, 29)
    }
    assert set(prices) == expected and len(groups) == 50
    seen = set()
    counts = [0, 0, 0]
    steps = cells = checks = points = 0
    for line in (directory / "LatePlans.txt").read_text(encoding="ascii").splitlines():
        data = line.split()
        j, k, m, u, h, z, x, y = map(int, data[:8])
        key = j, k, m
        assert (
            x == y == 0 and key in groups and key not in seen and min(u, h, z) >= 4096
        )
        seen.add(key)
        plan = Plan(j, 16 << k, m, Q(u, 4096), Q(h, 4096), Q(z, 4096))
        recipes = []
        for item in data[8:]:
            a, b, c = item.split(",")
            recipes.append((int(a), int(b), int(c, 16)))
            assert min(recipes[-1]) >= 0
        V, num, tests = plan.check(recipes)
        steps += len(recipes)
        cells += num
        points += tests
        for n in groups[key]:
            row = prices[j, k, n]
            assert row[:4] == (m, u, h, z)
            assert initial(plan.width, n, V) == row[-2], ("opening", j, k, n)
            checks += tariff(j, k, n, *row[1:])
            counts[k] += row[-1]
    assert set(groups) == seen
    print(
        len(groups),
        "plans",
        steps,
        "steps",
        cells,
        "cells",
        points,
        "integer arguments",
    )
    print(len(prices), "prices", checks, "profile tests", *counts, "total", sum(counts))
    assert (steps, cells, checks) == (1762, 36984, 64992)
    assert counts == [63918591, 23753765, 1460816]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    check(parser.parse_args().directory)
