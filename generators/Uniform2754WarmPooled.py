"""Generate exact pooled warm-load panels, transition rates and ledgers."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial, perm
from pathlib import Path

from Uniform2754WarmBooks import lanes, ranks
from Uniform2754WarmMenus import coefficients

ROOT = Path(__file__).resolve().parents[1]
UNIT = 1 << 500
TICK = 1 << 360


@cache
def positive(c, h):
    rows = (ROOT / "data/Uniform2754WarmMoments.txt").read_text().splitlines()
    z = {(i, j): v for i, j, v in (map(int, row.split()) for row in rows)}
    numerator = sum(comb(h, i) * (-256) ** (h - i) * z[c, i] for i in range(h + 1))
    return Q(max(0, numerator), (1020 * 32400**2) ** 79)


@cache
def bins(u, b, s, m):
    return Counter(lanes(u, b, s, m, f) for f in ranks(b))


@cache
def columns(u, b, s, l, m, t):
    # Pack the coefficient index in 560-bit limbs before inclusion-exclusion.
    def project(a, c, d, e, g, j):
        return (a + (c << 560)) ** l * (d + (e << 560)) ** m * (g + (j << 560)) ** t

    return [
        sum(freq * project(*row) for row, freq in bins(u, b, s, x).items())
        for x in range(16)
    ]


@cache
def rank(u, b, l, n, j, x):
    r = {0: 255, 1: 255, 7: 1445, 8: 2025}[b]
    den = r * (16 * r) ** (l + n) * 4096**n

    def cost(t):
        def lane(s):
            words = columns(u, b, s, l, n - t, t)
            return sum(
                (-1) ** (x ^ y).bit_count() * ((v >> (560 * j)) % (1 << 560))
                for y, v in enumerate(words)
                if x & y == x
            )

        def up(v, d):
            return (max(0, v) * UNIT + d - 1) // d

        if b == 8:
            return up(lane(1), den)
        a = lane(0)
        return up(a, den) + (up(lane(2) - a, 2 * den) if j < l + n else 0)

    return Q(max(cost(t) for t in range(n + 1)), UNIT)


def band(n, i):
    t = min(n, 2)
    return sum(
        comb(t, h) * 4**h * comb(n - t, i - h) * 2 ** (i - h)
        for h in range(min(i, t) + 1)
    )


def padded(x):
    return Q(ceil(x * TICK), TICK)


@cache
def broad(s, R, j, N, p, y):
    z = 4 - j - p - s
    k = min(N, 3)
    mass = sum(comb(k, h) * comb(N - h, p - h) for h in range(min(k, p) + 1)) * 2**p
    return Q(factorial(p) * perm(R, s) * mass, 2048**p) * sum(
        comb(z, i) * positive(j, y + i) / Q(256**i) for i in range(z + 1)
    )


@cache
def menu(front):
    return coefficients(4, front)


@cache
def rough(c, v, n, j, f, g):
    N = 4 - c - n
    x = Q(0)
    for (ff, a, h), left in menu(True).items():
        if ff != f or a > N:
            continue
        for (gg, s, e, k), right in menu(False).items():
            if gg != g or s > c - v:
                continue
            for r in range(min(h, e - s) + 1):
                p = a + e - s - r
                if p <= N and h + k - r <= 4:
                    x += (
                        Q(left * right, 1 << (42 * (a + e) + 11 * s))
                        * comb(h, r)
                        * perm(e - s, r)
                        * broad(s, c - v, j, N, p, h + k - r)
                    )
    return x


@cache
def tail(q, c, v, f):
    if q == 3:
        import re

        text = (ROOT / "src/Uniform2754ChainWarmProofQ3Panel.lean").read_text()
        pair = re.search(rf"\| {c}, {v}, {f} => \((\d+) / (\d+) : ℚ\)", text)
        return Q(int(pair[1]), int(pair[2])) if pair else Q(0)
    return padded(
        sum(
            band(4 - c, n)
            * rank(16, 8, v, n, j, w)
            * rough(c, v, n, j, f, w.bit_count())
            for w in range(16)
            for n in range(3 - c)
            for j in range(v + n + 1)
        )
    )


def base(q, d, l):
    return padded(
        sum(
            band(q - l, n) * rank(16, 7, l, n, j, m) * tail(q, l + n, j, m.bit_count())
            for m in range(1 << d, 16, 2 << d)
            for n in range(q - 1 - l)
            for j in range(l + n + 1)
        )
    )


@cache
def common(q, u, p, l):
    if p == 0:
        return max(base(q, d, l) for d in range(4))
    b = 7 - p
    return padded(
        sum(
            band(q - l, n)
            * rank(u if b == 1 else 16, b if b < 2 else 7, l, n, j, 0)
            * common(q, u, p - 1, j)
            for n in range(q + 1 - l)
            for j in range(l + n + 1)
        )
    )


def price(t):
    return f"({t.numerator} / {t.denominator} : ℚ)"


def panel():
    for c in range(3):
        for v in range(c + 1):
            for f in range(1, 5):
                t = tail(4, c, v, f)
                if t:
                    yield f"  | {c}, {v}, {f} => {price(t)}"


def ledger(q):
    for i, u in enumerate([16, 32, 64]):
        for p in range(8):
            if i and p <= 5:
                continue
            for l in range(q + 1):
                v = common(q, u, p, l)
                if v:
                    yield f'  | {i if p>5 else "_"}, {p}, {l} => {price(v)}'


def words():
    for k, (u, b) in enumerate([(16, 7), (16, 1), (32, 1), (64, 1), (16, 0)]):
        for l in range(5):
            w = 0
            for n in range(5 - l):
                for j in range(n + l + 1):
                    x = rank(u, b, l, n, j, 0) * UNIT
                    assert x.denominator == 1 and x < 2**512
                    w += int(x) << (512 * (5 * n + j))
            yield f"| {k}, {l} => {hex(w)}"


def emit(out, name, **tables):
    template = Path(__file__).with_name("warm") / (name + ".lean.in")
    body = template.read_text()
    for key, rows in tables.items():
        assert body.count("@" + key + "@") == 1
        body = body.replace("@" + key + "@", "\n".join(rows))
    header = (
        "-- Generated by generators/Uniform2754WarmPooled.py from src/Alias29Alphabet.lean,\n"
        "-- src/Uniform2754OrdinaryGapLimits.lean, src/Uniform2754ChainWarmProofQ3Panel.lean\n"
        "-- and data/Uniform2754WarmMoments.txt.\n"
    )
    dest = out / ("Uniform2754ChainWarmProof" + name + ".lean")
    dest.write_text(header + body)
    print(sha256(dest.read_bytes()).hexdigest(), dest.name, sep="  ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    out = parser.parse_args().out
    out.mkdir(parents=True, exist_ok=True)
    emit(out, "Q3Data", ledgerQ3=ledger(3))
    emit(out, "FourCore", panel=panel(), ledgerQ4=ledger(4))
    emit(out, "FourRates", words=words())
