"""Four-slot rank laws and two final turns for the early coverage bound."""

import re
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[3]
BOOKS = (("top", 255), ("second", 255), ("middle", 1445), ("last", 2025))
BASE = 2048


@cache
def alphabet():
    data = (ROOT / "src/Alias29Alphabet.lean").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210"
    )
    return data.decode()


@cache
def words(book):
    src = alphabet()
    name, n = BOOKS[book]
    match = re.search(r"^def " + name + r" : Nat := 0x([0-9a-f]+)$", src, re.M)
    assert match
    z = int(match[1], 16)
    assert z >> (16 * n) == 0
    return Counter(
        tuple((z >> (16 * i + 4 * j)) & 15 for j in range(4)) for i in range(n)
    )


def losses(target, helpers):
    # Forbid a win by one helper on every date in S.
    counts = [0] * 16
    for word, w in helpers.items():
        mask = sum(1 << d for d in range(4) if word[d] < target[d])
        counts[mask] += w
    for a in (1, 2, 4, 8):
        for s in range(16):
            if not s & a:
                counts[s] += counts[s | a]
    return counts


def profile(low, s, r):
    mask = s & (-1 << r)
    a = sum(
        (8 >> (d - r)) * low[mask & ((1 << d) - 1)]
        for d in range(r, 4)
        if not mask >> d & 1
    )
    b = (1 << r) * low[mask]
    return a, b


@cache
def profiles(book):
    # (a,b) represents (a+b z)/(16 radix) for a center that starts at r.
    helpers = words(book)
    out = [Counter() for s in range(16)]
    for target, mult in helpers.items():
        low = losses(target, helpers)
        for s in range(16):
            out[s][tuple(profile(low, s, r) for r in range(5))] += mult
    return out


def times(row, a, b):
    # Multiply by a+b z modulo z^len(row).
    return [a * row[0]] + [a * x + b * y for x, y in zip(row[1:], row)]


class End(NamedTuple):
    mid: int
    opp: int
    leaf: int
    sib: int
    a: int
    b: int
    c: int


def children(x):
    return (2 * x % 2049, (2 * x + 1) % 2049)


def columns(site, alphabet):
    m = children(site)
    for u, v in product((0, 1), repeat=2):
        f = children(m[u])
        for (a, b, c), weight in alphabet.items():
            yield End(m[u], m[1 - u], f[v], f[1 - v], a, b, c), weight


def mask(a, b):
    # Alias29ContactsGuard, End and GuardR/S/T/X.
    r = a.mid == b.opp or (a.opp == b.opp and b.a <= a.a)
    s = a.leaf == b.sib or (a.sib == b.sib and b.b <= a.b)
    t = (a.leaf == b.leaf and b.c <= a.c) or (
        a.sib == b.leaf and a.b == 13 and b.c == 0
    )
    x, y = children(b.opp)
    pair = children(a.mid)
    return int(s) | int(t) << 1 | int(r or x in pair) << 2 | int(r or y in pair) << 3


def extend(row, counts):
    out = [0] * 16
    for i, x in enumerate(row):
        if x:
            for j, y in counts.items():
                out[i | j] += x * y
    return out


@cache
def union_counts():
    text = alphabet()
    bits = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", text, re.M)[1], 16)
    ranks = Counter()
    for _ in range(255):
        bits, w = divmod(bits, 65536)
        ranks[w % 16, (w // 16) % 16, w // 256] += 1
    assert bits == 0 and sum(ranks.values()) == 255
    sites = [
        x
        for x in range(1, 2049)
        if any(z < 4 for y in children(x) for z in children(y))
    ]
    assert sites == [512, 513, 1024, 1025, 1536, 1537]
    center = list(columns(0, ranks))
    outside = [a for site in sites for a in columns(site, ranks)]
    counts = [[0] * 5 for _ in range(13)]
    for target, mult in center:

        def hist(words):
            h = Counter()
            for word, weight in words:
                h[mask(word, target)] += weight
            return h

        inside, other = hist(center), hist(outside)
        assert sum(inside.values()) == 1020 and sum(other.values()) == 6120
        row = [1] + [0] * 15
        for c in range(13):
            v = row
            for j in range(5):
                assert sum(v) == 1020**c * 6120**j
                counts[c][j] += mult * v[15]
                v = extend(v, other)
            row = extend(row, inside)
    assert counts[1][0] == 2320
    return counts


@cache
def guardend(rate):
    p = Q(rate, 2048)
    return [
        min(
            Q(1),
            sum(
                Q(n, 1020 ** (1 + c + h) * factorial(h)) * p**h
                for h, n in enumerate(row)
            ),
        )
        for c, row in enumerate(union_counts())
    ]


def check_sites():
    # Coordinates are relative to the starting point of the last nine turns.
    support = {-1024, -513, -512, 512, 513, 1024}
    # A contact anywhere in the last nine turns cannot return to that band.
    for d in range(1, 10):
        for x in range(1 + (1 << (9 - d))):
            start = ((1024 + x) << d) % 2049
            assert all(
                (start + z) % 2049 not in range(1024, 1537) for z in range(1 << d)
            )

    def signed(z):
        return (z + 1024) % 2049 - 1024

    for u in range(512):
        present = {u, u + 1, u + (-1 if u & 1 else 2)}
        for n in range(2, 10):
            length = 1 << (n - 2)
            opposite = 1 - ((u >> (n - 1)) & 1)
            base = (u // (4 * length)) * 4 * length + 3 * length * opposite
            for x in range(length + 1):
                y = base + x
                assert y not in present and 0 <= y <= 512
                present.add(y)
                rel = 1024 + y - u
                # Date 44. Discard both endpoints when n=9.
                if n < 9 or 0 < x < length:
                    assert signed(rel) not in support
                # Date 45. Only the far boundary is used if n=2.
                if n == 2 and x != opposite:
                    continue
                for bit in (0, 1):
                    parent = signed((rel + (u & 1) - bit) * 1025)
                    assert parent not in support and abs(parent) not in (0, 1023)
