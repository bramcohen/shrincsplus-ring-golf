"""Recompute FourRates and TraceRootRates candidates from the public alphabet."""
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
import re

CASES = ((16, 7), (16, 1), (32, 1), (64, 1), (16, 0))
ALPHABET = Path("src/Alias29Alphabet.lean")
TRACE = Path("src/Uniform2754ChainWarmProofTraceLight.lean")


@cache
def ranks(b):
    name, count = {0: ("top", 255), 1: ("second", 255), 7: ("middle", 1445)}[b]
    raw = ALPHABET.read_text()
    word = int(re.search(r"def " + name + r" : Nat := (0x[0-9a-f]+)", raw)[1], 16)
    points = [tuple((word >> (16*i+4*j)) & 15 for j in range(4)) for i in range(count)]
    # Cumulative grid, queried at digit-1 on the selected axes.
    strides = [16**j for j in range(4)]
    grid = [0]*16**4
    for point in points:
        grid[sum(x*s for x, s in zip(point, strides))] += 1
    for s in strides:
        for ix in range(len(grid)):
            if ix//s % 16:
                grid[ix] += grid[ix-s]

    def read(point, mask):
        ix = 0
        for j, x in enumerate(point):
            if mask >> j & 1:
                if not x:
                    return 0
                ix += (x-1)*strides[j]
            else:
                ix += 15*strides[j]
        return grid[ix]
    return [[read(point, m) for m in range(16)] for point in points]


@cache
def catalogue(u, b, mode, wanted):
    # Uniform2754ChainRimHistGen.lanes, combining equal signed rows.
    start = 4 if b == 0 else {16: 3, 32: 2, 64: 1}[u] if b == 1 else 0
    rows = Counter()
    for f in ranks(b):
        for m in range(16):
            if m & wanted != wanted:
                continue

            def entrants(first):
                stop = carry = 0
                for i in range(first, 4):
                    if not (m >> i) & 1:
                        stop += 16*f[0]
                    stop += mode*16*f[m & (1 << i)]
                    for j in range(i+1, 5):
                        if (m >> j) & 1:
                            continue
                        value = f[m & ((1 << j) - (2 << i))]
                        if j == 4:
                            carry += (2 << i)*value
                        else:
                            stop += ((16 >> j) << i)*value
                return stop, carry
            left = sum((8 >> i)*f[m & ((1 << i)-1)] for i in range(4) if not (m >> i) & 1)
            row = left, f[m], *entrants(start), *entrants(max(start, 2))
            rows[row] += (-1)**(m ^ wanted).bit_count()
    return [(r, v) for r, v in rows.items() if v]


@cache
def column(u, b, l, n, t, mode, wanted):
    q = l+n
    # No carries within a product. The largest row sum is at most 620000
    # and 620000^28 < 2^560. Accumulate the signed coefficients separately.
    result = [0]*(q+1)
    mask = (1 << 560)-1
    for row, mult in catalogue(u, b, mode, wanted):
        if sum(row) > 620000 or q > 28:
            raise ValueError("coefficient bound")
        a, c, d, e, g, h = row
        poly = (a+(c << 560))**l * (d+(e << 560))**(n-t) * (g+(h << 560))**t
        for j in range(q+1):
            result[j] += mult*(poly & mask)
            poly >>= 560
    return result


def lanes(u, b, l, n, t, j, wanted=0):
    r = len(ranks(b))
    den = (16*r)**(l+n) * 4096**n * r
    cost = column(u, b, l, n, t, 0, wanted)[j]
    diff = column(u, b, l, n, t, 2, wanted)[j] - cost

    def up(value, scale):
        return ((max(value, 0) << 500) + scale-1)//scale
    return up(cost, den), 0 if j == l+n else up(diff, 2*den)


def root():
    expected = {(int(k), int(z == "true")): int(v, 16) for k, z, v in
                re.findall(r"\| (\d+), (false|true) => (0x[0-9a-f]+)", TRACE.read_text())}
    actual = {}
    for l in range(29):
        pairs = [lanes(16, 0, l, 0, 0, j) for j in range(l+1)]
        for flag in range(2):
            if any(pair[flag] >= 1 << 560 for pair in pairs):
                raise ValueError("limb overflow")
            word = sum(pair[flag] << (560*j) for j, pair in enumerate(pairs))
            if expected.get((l, flag)) != word:
                raise ValueError(f"TraceLight mismatch at {l}, {flag}")
            actual[l, flag] = word
    if actual != expected:
        raise ValueError("unexpected TraceLight domain")
    return "".join(f"{value:x}\n" for value in actual.values())


def four():
    for case, (u, b) in enumerate(CASES):
        for l in range(5):
            for n in range(5-l):
                for j in range(l+n+1):
                    value = max(sum(lanes(u, b, l, n, t, j)) for t in range(n+1))
                    yield f"{case} {l} {n} {j} {value:x}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new directory for the two data files")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir()
    for name, text in (("TraceRootRates", root()), ("FourRates", "".join(four()))):
        print(name, len(text.splitlines()), sha256(text.encode()).hexdigest())
        if args.out:
            (args.out / (name + ".txt")).write_text(text)


if __name__ == "__main__":
    main()
