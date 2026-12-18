"""Compute all 2,016 GatherPool values from the alphabet using Python integers."""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
import re

import Uniform2754ChainFootprintPackets as packets
from Uniform2754ChainStorePackEmit import ROOT, require

SOURCES = ("Alias29Alphabet", "Alias29ContactsPairGather", "Alias29ContactsPairGatherCell",
           "Alias29ContactsPairRankLite", "Alias29FastRows", "Alias29PinAllCore")
PIN = "785bb3cd649e6bc906e8d995bc05415cde77dbf1a1ba459b6708f16525d8baee"
PARAMS = {0: ("top", 255, 8), 1: ("second", 255, 7),
          2: ("middle", 1445, 9), 9: ("last", 2025, 8)}
R = 1 << 160
T = 1 << 1120


def alphabet() -> str:
    inputs = {n: (ROOT / (n + ".lean")).read_text(encoding="utf8") for n in SOURCES}
    h = sha256()
    for n in SOURCES:
        h.update((n + "\n" + inputs[n]).encode("utf8"))
    require(h.hexdigest() == PIN, "changed alphabet or matrix definitions")
    return inputs["Alias29Alphabet"]


@lru_cache(maxsize=4)
def grid(b: int, source: str):
    """Form the 16 projections per word and the strict cumulative grid."""
    name, r, t = PARAMS[b]
    m = re.search(r"def " + name + r" : Nat := (0x[0-9a-f]+)", source)
    require(m is not None, "missing alphabet")
    raw = int(m[1], 16)
    require(raw < 1 << (16*r), "extra alphabet words")
    side = t+1
    steps = [side**k for k in range(4)]
    tab = [0]*side**4
    mass = Counter()
    for j in range(r):
        word = [(raw >> (16*j+4*k)) & 15 for k in range(4)]
        require(max(word) < t, "out of range digit")
        tab[sum((digit+1)*k for digit, k in zip(word, steps))] += 1
        mass.update(product(*[(digit, t) for digit in word]))
    for k in steps:
        for j in range(len(tab)):
            if j//k % side:
                tab[j] += tab[j-k]

    def c(x, y, z, w):
        return tab[((w*side+z)*side+y)*side+x]

    require(c(t, t, t, t) == r and sum(mass.values()) == 16*r, "wrong grid size")
    rows = []
    for (x, y, z, w), weight in mass.items():
        center = (R*c(x, y, z, w) + 8*r*(x == t) + 4*c(x, t, t, t)*(y == t)
                  + 2*c(x, y, t, t)*(z == t) + c(x, y, z, t)*(w == t))
        sums = [1]
        for _ in range(6):
            sums.append(1 + sums[-1]*center*T)
        narrow = (
            2*R*c(t, y, z, w) + 16*r*(x == t) + 8*r*(y == t)
            + 4*c(t, y, t, t)*(z == t) + 2*c(t, y, z, t)*(w == t),
            4*R*c(t, t, z, w) + 16*r*(y == t) + 8*r*(z == t) + 4*c(t, t, z, t)*(w == t),
            8*R*c(t, t, t, w) + 16*r*(z == t) + 8*r*(w == t),
            16*R*r + 16*r*(w == t),
        )
        counts = (c(x, t, t, t), c(t, y, t, t), c(t, t, z, t), c(t, t, t, w))
        wide = [v + 32*d for v, d in zip(narrow, counts)]
        bounded = sum(1 << i for i, k in enumerate((x, y, z, w)) if k < t)
        rows.append((weight, bounded, sums, (wide, narrow)))
    return r, rows


def falling(n: int, k: int) -> int:
    return prod(range(n-k+1, n+1))


def terms(start: int, mask: int):
    """Skip only zero reserve, falling-factorial or positive-power terms."""
    if mask & ((1 << start) - 1):
        return
    a = 2*(mask & 3).bit_count()
    b = 2*(mask >> 2).bit_count()
    for e in range(a, 7):
        for j in range(b, 7-e):
            if (start >= 2 and e > a) or (start >= 4 and j > b):
                continue
            yield 7*e+j, e-a, j-b, 6-e-j, falling(e, a)*falling(j, b)


def evaluate(shape: int, source: str):
    """Accumulate the signed sums before the individual Nat truncations."""
    _, b = packets.CASES[shape]
    start = max(0, 4-shape)
    r, rows = grid(b, source)
    active = []
    sums = {}
    for mask in range(16):
        points = list(terms(start, mask))
        if not points:
            continue
        indices = [j for j in range(4) if mask >> j & 1]
        for out in range(2):
            orientation = (mask >> 1) | (out << 3)
            values = [[0]*49 for _ in range(2)]
            sums[mask, out] = values
            active.append((orientation, points, indices, values))

    for weight, bounded, series, offers in rows:
        for mode, prices in enumerate(offers):
            low, high = sum(prices[start:2]), sum(prices[max(2, start):])
            lp = [low**i for i in range(7)]
            hp = [high**i for i in range(7)]
            reserve = [128*r*(16*r+p) for p in prices]
            for orientation, points, indices, values in active:
                if orientation & ~bounded:
                    continue
                z = weight << (4-len(indices))
                if (bounded ^ orientation).bit_count() & 1:
                    z = -z
                for j in indices:
                    z *= reserve[j]
                acc = values[mode]
                for key, l, h, length, coef in points:
                    power = lp[l]*hp[h]
                    if power:
                        acc[key] += z*coef*power*series[length]

    def gathered(mask, out, mode, key):
        pair = sums.get((mask, out))
        return max(0, pair[mode][key]) if pair else 0

    for e in range(7):
        for j in range(7-e):
            for i, out in product(range(2), repeat=2):
                key = 7*e+j
                wide = gathered(0, out, 0, key)
                narrow = gathered(0, out, 1, key)
                extra = sum(gathered(m, out, v, key) for m in range(i, 16, 2) if m for v in range(2))
                yield (shape, e, j, i, out), (0 if i else 8*narrow, 0 if i else 4*max(0, wide-narrow), extra)


def main() -> None:
    source = alphabet()
    expected = {}
    for name, text in packets.originals().items():
        shape, e, rows = packets.SPECS[name]
        for m in re.finditer(r"(?m)^def packet(\d)(\d)(\d)_([01])([01]) := trio (.+)$", text):
            key = tuple(map(int, m.groups()[:-1]))
            require(key[:2] == (shape, e) and key[2] in rows and key not in expected, "duplicate or wrong key")
            expected[key] = tuple(int(x, 16) for x in m[6].split())
    actual = {}
    for shape in range(6):
        for key, triple in evaluate(shape, source):
            require(key not in actual and triple == expected.get(key), f"mismatch for {key}")
            actual[key] = triple
    require(len(actual) == 672 and actual == expected, "incomplete matrix coverage")
    print("All 672 triples and 2016 individual values agree with the alphabet calculation.")


if __name__ == "__main__":
    main()
