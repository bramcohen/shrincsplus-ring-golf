"""Detailed Product exits, marked profiles, dyadic splits and cumulative rounding."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import accumulate
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeProductEdges import compare
import Uniform2754WorkerThreeProductLinear as L
import Uniform2754WorkerThreeProductSignals as S

EXPECTED = "8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056"


def multiply(poly, factor):
    # For long and short counts a,b use the index 16*a+b.
    out = defaultdict(int)
    for delta, w in zip((16, 1, 0), factor):
        if w:
            for i, v in poly.items():
                out[i + delta] += w * v
    return out


def evaluate(rows, role, full):
    out = defaultdict(int)
    for (center, other, first), coeff in S.marked(rows, role).items():
        if not full:
            # At bin variable one the signed sums need only ordinary integers.
            base = S.BIN - 1
            coeff = (coeff + base // 2) % base - base // 2
            assert coeff % 2048 == 0
            other = tuple(v % base for v in other)
            first = tuple(v % base for v in first)
        if not coeff:
            continue
        entrants = {0: coeff}
        if first:
            entrants = multiply(entrants, first)
        for m in range(bool(first), 5):
            if not entrants:
                break
            block = entrants
            for k in range(9 - m):
                if not full or k:
                    for idx, n in block.items():
                        a, b = divmod(idx, 16)
                        if not full or a + b < k + m:
                            out[k, m, a, b] += n
                if k < 8 - m:
                    block = multiply(block, center)
            if m < 4:
                entrants = multiply(entrants, other)
    return out


def prefixes(shape, role, ordinary, full):
    total = evaluate(ordinary, role, False)
    packed = evaluate(full, role, True)
    for key, raw in total.items():
        k, m, a, b = key
        den = 2048 * L.denominator(shape, k, m)
        assert 0 <= raw <= 4 * den < S.BIN
        assert raw % 2048 == 0
        z = packed.pop(key, 0)
        bins = []
        for _ in range(16):
            z, amount = divmod(z, S.BIN)
            bins.append(amount)
        flat = raw - sum(bins)
        assert z == 0 and flat >= 0
        if raw:
            yield key, list(accumulate([flat, *bins]))
    assert not any(packed.values())


def sigma(shape, i):
    if shape or not i:
        return [(0, Q(1))]
    a = Q(1, 16) if i == 1 else Q(2, i)
    shift = max(t for t in range(-4, 1) if Q(2) ** t <= a)
    fraction = a / Q(2) ** shift - 1
    return [(shift, 1 - fraction), (shift + 1, fraction)]


def rounded(shape, key, prefix):
    k, m, a, b = key
    den = 2048 * L.denominator(shape, k, m)
    mix = sigma(shape, k + m - a - b)
    slots = [Q(prefix[0])] + [Q(0)] * 20
    for j, (l, r) in enumerate(zip(prefix, prefix[1:])):
        if l != r:
            for shift, w in mix:
                if w:
                    i = 5 + j - m + shift
                    assert 1 <= i <= 20
                    slots[i] += (r - l) * w
    tops = [0] + [ceil(v * 2**60 / den) for v in accumulate(slots)]
    diff = [y - x for x, y in zip(tops, tops[1:])]
    assert min(diff) >= 0
    return diff


def shape_rows(shape, linear):
    totals = defaultdict(int)
    raw = S.profiles(shape)
    merged = {}
    for role in range(len(S.ROLES) if shape >= 4 else 1):
        for key, prefix in prefixes(shape, role, *raw):
            if role == 0:
                k, m, a, b = key
                totals[k, m, k + m - a - b] += prefix[-1]
            label = (shape, min(2, role), *key)
            if label in merged:
                prefix = list(map(max, prefix, merged[label]))
            merged[label] = prefix
    for (s, k, m), row in linear.items():
        if shape == s and m <= 4 and k + m <= 8:
            for i, v in enumerate(row):
                assert totals.pop((k, m, i), 0) == 2048 * v
    assert not totals
    return {key: rounded(shape, key[2:], prefix) for key, prefix in merged.items()}


def generate():
    data = {}
    linear = L.survivors()
    for shape in range(6):
        group = shape_rows(shape, linear)
        print("Shape", shape, "rows", len(group), L.digest(group), flush=True)
        data.update(group)
    assert len(data) == 5863 and L.digest(data) == EXPECTED
    print("Detailed rows", len(data), L.digest(data))
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = ArgumentParser()
    parser.add_argument(
        "--compare", type=Path, help="Checkout with shared and pilot banks"
    )
    root = parser.parse_args().compare
    rows = generate()
    if root is not None:
        compare(rows, root)
