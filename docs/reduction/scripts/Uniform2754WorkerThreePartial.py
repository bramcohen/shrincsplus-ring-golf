"""Evaluate the paper upper bounds for the 622 partial events.

Use Python 3.11+ with -IB. The side calculation uses C++17 with unsigned
128-bit integers. Computing integer prefixes also needs Boost headers.
See Uniform2754WorkerThreePartial.md for the source assumptions.
"""

import argparse
import itertools
import os
import shlex
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeDeep as dd

W = 2049
N = W - 1
UNIT = 1 << 192
CEIL = 1 << 1536
FIX = 1 << 32


def need(ok, key):
    if not ok:
        raise ValueError(key)


def check_geometry():
    # Allow all positive target tails. The actual last oriented bit is 1.
    checked = Counter()
    for j in range(26, 34):
        b = j - j % 4
        for age in range(11):
            r = j + 1 - age
            base = 1 if r <= b - 12 or (r <= b - 8 and j % 4 >= 2) else 2
            for offset in range(-4, 5):
                prior = {1: 1, 2: 2}.get(abs(offset), 4)
                rate = min(base * prior, 2 ** (11 - age))
                for i in range(11 - age):
                    span = 1 << (age + i)
                    if span * rate >= N:
                        continue
                    start = offset * span
                    for tail in range(1, 1 << age) if age else (0,):
                        lo = ((tail - 1) << i) + 1024
                        checked["release"] += 1
                        if (lo - start) % W < span or (start - lo) % W <= 1 << i:
                            assert (age, offset, i, rate, span) == (0, 1, 9, 2, 512)
                            checked["double"] += 1
        for i in range(10):
            # C is one step to the right of the oriented sibling.
            assert 2 * (1 << i) <= 1024
    assert checked["double"] == 8
    for i in range(10):
        for x in range(1 + (1 << i)):
            for t in range(i + 1, 11):
                u = 1 << (t - i)
                start = (x + 1024) * u
                for a in range(u):
                    y = (start + a) % W - 1024
                    checked["paths"] += 1
                    if 0 <= y <= 1 << t:
                        d = min(y, 1024 - y)
                        assert t == 10 and d < u // 2
                        assert (x == 0 and y > 512) or (x == 1 << i and y < 512)
                        assert max(24, 2 << d.bit_length()) <= max(24, u)
                        checked["returns"] += 1
    # The terminal point estimate for U and the LateProof profile scale.
    for width, t in itertools.product(dd.WIDTH, range(27, 47)):
        u = 1 << t
        assert N * ((width * u + 2048) // W - u // W) <= (width - 1) * u
    assert dict(checked) == {
        "release": 66448,
        "double": 8,
        "paths": 22506,
        "returns": 2046,
    }
    print("Release and return checks", dict(checked))


@cache
def powers(z):
    hi = lo = UNIT + (z << 128)
    # Intervals for (1+z/2^64)^(2^(64-i)), i=0..10.
    arr = []
    for i in range(65):
        if i >= 54:
            arr.append((lo, hi))
        hi = (hi * hi + UNIT - 1) // UNIT
        lo = lo * lo // UNIT
    return arr[::-1]


@cache
def params(p, z):
    # The bonus ratio g/(1+p*g/1000) increases in g.
    vals = [r - UNIT for _, r in powers(z)]
    b = [ceil(F(v * 1000 * 2**32, 1000 * UNIT + p * v)) for v in vals]
    fac = [UNIT + (p * v + 999) // 1000 for v in vals]
    return b, fac


@cache
def power(x, n, up):
    r = UNIT
    eps = UNIT - 1 if up else 0
    while n:
        if n & 1:
            r = (r * x + eps) // UNIT
        x = (x * x + eps) // UNIT
        n >>= 1
    return r


@cache
def bulk(L, p, z, H):
    _, h = params(p, z)
    acc = UNIT
    for i in range(H):
        f = power(h[i], (L << i) - 1, True)
        g = power(h[i + 1], 2, True)
        acc = (acc * f * g + UNIT**2 - 1) // UNIT**2
    return acc


def scale(L, p, z, H, V):
    lo, _ = powers(z)[H]
    return F(bulk(L, p, z, H), power(lo, (L << H) - V, False))


def line(L, p, z):
    return " ".join(map(str, (L, p, *params(p, z)[0]))) + "\n"


def menu(L, short):
    if L > 8 and short:
        yield from ((10, 5), (19, 3), (38, 3))
        return
    yield from ((10, 5), (13, 4), (16, 4), (19, 3), (24, 3), (30, 3), (38, 3), (48, 2))
    if L <= 8:
        yield from (
            (8, 5),
            (9, 6),
            (10, 6),
            (11, 6),
            (12, 6),
            (13, 6),
            (14, 6),
            (16, 5),
            (19, 5),
            (22, 5),
            (26, 4),
            (32, 4),
        )
    if L <= 4:
        yield from (
            (8, 7),
            (9, 7),
            (10, 7),
            (11, 7),
            (12, 7),
            (13, 7),
            (15, 7),
            (18, 6),
        )
    if L == 1:
        for p in (8, 9, 10, 11, 12, 13, 14, 16, 19, 24):
            for z in (8, 9, 10):
                yield p, z


def check_side(program, L, p, z):
    # Independent periodic antiderivative. Do not copy the C++ wrap cases.
    work = subprocess.check_output([program, "--audit"], input=line(L, p, z), text=True)
    records = work.splitlines()
    need(len(records) == 45, "audit records")
    bonus, _ = params(p, z)
    gains = []
    for i in range(11):
        row = list(map(int, records[33 + i].split()))
        assert len(row) == W
        for delta, val in enumerate(row):
            cost = FIX
            for d in range(10 - (L - 1).bit_length()):
                w = L << d
                start = (delta << d) - 1024
                length = (N >> i) << d

                def before(x):
                    q, s = divmod(x, W)
                    return (q * (w - 1) + max(0, min(s, w) - 1)) * bonus[d] + (
                        2 * q + int(s > 0) + int(s > w)
                    ) * bonus[d + 1]

                a = before(start + length) - before(start)
                cost += (a + length - 1) // length
            assert val == cost, (L, i, delta)
        gains.append(row)

    # Explicitly enumerate every minimal side of length <=32. Build
    # the tiles from their generation and column rather than from lowbit.
    tiles = {}
    for i in range(11):
        for x in range(1 + (1 << i)):
            r = 1 << (10 - i)
            b = (2 * x + 1) * r
            if b > 32:
                continue
            fee = F(p, 1000)
            if i == 10:
                fee += F(1, max(24, 2 << x.bit_length()))
            if i < 10 and x == 0:
                fee *= max(F(1), F(24, r))
            assert b not in tiles
            tiles[b] = (i, b - 2 * r, ceil(fee * FIX))
    assert set(tiles) == set(range(1, 33))
    trails = [[(0,)]]
    checked = 0
    for b in range(1, 33):
        left = tiles[b][1]
        trails.append(
            [
                v + (b,)
                for r, row in enumerate(trails)
                if left <= r + L
                for v in row
                if len(v) == 1 or v[-2] + L < left
            ]
        )
    for y, paths in enumerate(trails):
        subtotal = 0
        for path in paths:
            prod = 1
            for b in path[1:]:
                i, left, fee = tiles[b]
                prod *= (fee * gains[i][(left - y) % W] + FIX - 1) // FIX
            subtotal += prod << (32 * (33 - len(path)))
        exact = F(subtotal, FIX**32)
        m, e = map(int, records[y].split())
        observed = F(m) * F(2) ** e
        assert exact <= observed <= exact * (1 + F(1, 2**40)), (L, p, z, y)
        checked += len(paths)
    return checked


def side_prices(program, short, path, save):
    order = [(L, p, z) for L in range(1, 97) for p, z in menu(L, short)]
    expected = (
        "4d9c3e1c4274b5aecb7527aeb19a89ce468be45d4846d8c081fcda9c3f83804a"
        if short
        else "3adb98e4b557611700e978d4d881a70b1f266571ed091a24fcf8287f059b4ad0"
    )
    if path:
        raw = path.read_bytes()
    else:
        text = subprocess.check_output(
            [program], input="".join(line(*key) for key in order), text=True
        )
        records = []
        for (L, p, z), result in zip(order, text.splitlines(), strict=True):
            length, price, m, e = map(int, result.split())
            need(
                (length, price) == (L, p)
                and 2**62 <= m < 2**63
                and -10000 < e < 10000,
                "bad result",
            )
            records.append(f"{L} {p} {z} {m} {e}\n")
        raw = "".join(records).encode()
    need(dd.digest(raw) == expected, "side arithmetic differs from reference")
    if save:
        with save.open("xb") as f:
            f.write(raw)
    side = dd.unique(
        ((L, p, z), F(m) * F(2) ** e)
        for L, p, z, m, e in (map(int, s.split()) for s in raw.splitlines())
    )
    assert list(side) == order
    print("Side choices and digest", len(side), dd.digest(raw))
    return side


@cache
def window(n, h, w):
    if not h:
        return min(w, n)
    v = min(w, (h + 1) * n)
    if 2 * w <= W:
        v = min(v, (n + window(n, h - 1, 2 * w)) // 2)
    return v


def gap(n, j):
    return next(w - 1 for w in range(1, 1025) if window(n, 34 - j, w) < w)


class Tariff:
    def __init__(self, side, short):
        self.side = side
        self.short = short
        self.prices = sorted({p for _, p, _ in side})

    @cache
    def terms(self, n, j):
        assert 26 <= j <= 33
        out = []
        for L in range(1, gap(n, j) + 1):
            h = min(34 - j, 10 - (L - 1).bit_length())
            w = L << h
            v = window(n, 34 - j - h, w) if h < 34 - j else 0
            assert 0 <= v <= w <= 1024
            best = {}
            for p, z in menu(L, self.short):
                x = ceil(CEIL * self.side[L, p, z] * scale(L, p, z, h, v))
                if p not in best or x < best[p]:
                    best[p] = x
            out.append([(self.prices.index(p), x) for p, x in best.items()])
        return out

    def price(self, n, j, loads):
        return 2 * sum(min(loads[i] * x for i, x in row) for row in self.terms(n, j))

    def direct(self, n, j, x):
        # Aggregate by degree, then take one load bound per p.
        loads = [
            ceil(UNIT * max(t * F(1000, p) ** d for d, t in enumerate(x)))
            for p in self.prices
        ]
        return F(self.price(n, j, loads), CEIL * UNIT)


def build(dest):
    source = Path(__file__).with_suffix(".cpp")
    flags = [
        *shlex.split(os.environ.get("CXX", "c++")),
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
    ]
    subprocess.run([*flags, source, "-o", dest], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    dd.row_options(parser)
    parser.add_argument(
        "--short", action="store_true", help="use three choices for lengths above eight"
    )
    parser.add_argument(
        "--audit-only",
        action="store_true",
        help="check geometry, gains and small sides only",
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--sides", type=Path, help="reuse a digest-checked transcript for this menu"
    )
    group.add_argument(
        "--save-sides", type=Path, help="save a new transcript outside the source tree"
    )
    args = parser.parse_args()
    if args.audit_only and (
        args.detail or args.save_rows or args.rows or args.sides or args.save_sides
    ):
        parser.error("row and side options require the full calculation")
    need(__debug__, "run without -O")
    inputs = dd.prepare()
    check_geometry()
    with tempfile.TemporaryDirectory() as work:
        program = Path(work) / "side"
        build(program)
        checks = sum(
            check_side(program, *case)
            for case in ((1, 10, 9), (2, 9, 7), (37, 19, 3), (96, 48, 2))
        )
        assert checks == 19383
        print("Small paths checked", checks, flush=True)
        if args.audit_only:
            return
        side = side_prices(program, args.short, args.sides, args.save_sides)
        costs = dd.price_rows(
            inputs,
            args.rows,
            args.save_rows,
            Tariff(side, args.short).direct,
            args.detail,
        )
        expected = 16701081 if args.short else 16701078
        assert sum(costs[j, "partial"] for j in range(26, 33)) == expected
        assert costs[33, "partial"] == 69
        assert sum(costs.values()) == (76261972 if args.short else 76261969)


if __name__ == "__main__":
    main()
