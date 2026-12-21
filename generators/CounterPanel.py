"""Turn a verified RowPrices panel into candidate ReadyEndAt caps and a seed.

Each input record is [r,f,c,s,price] in integer gridUnit units. The panel
must cover the live and due rows of SmallLane.RowPrices. This program
does not establish those bounds. The seed is common to all three widths.
"""

import argparse
import json
from collections import defaultdict
from functools import cache
from itertools import product
from math import perm
from pathlib import Path

from CounterFees import R, catalogue, center, coefficients, encode, ru

B = 1 << 768


@cache
def special(e, l):
    """Empty and singleton missing-mask sums, grouped by due cardinality.

    In calcOrient a finite coordinate contributes -1 for the empty mask.
    Choosing a singleton reverses exactly one sign, and the chosen
    coordinate must be finite. The four choices therefore sum to -n
    times the empty term when n coordinates are finite.
    """
    radix, rows = catalogue(2)
    size = 29 - e - l
    out = [([0] * size, [0] * size) for _ in range(1 + (e + l) // 2)]
    for flags, mass, c, offers in rows:
        n = 4 - sum(flags)
        terms = [0] * len(out)
        for mask in product(range(2), repeat=4):
            a, b = 2 * sum(mask[:2]), 2 * sum(mask[2:])
            if a > e or b > l:
                continue
            r = sum(mask)
            v = 0
            for p in zip(*offers):
                z = sum(p[:2]) ** (e - a) * sum(p[2:]) ** (l - b)
                for t, x in zip(mask, p):
                    z *= 128 * radix * (16 * radix + x) if t else 2
                v += z
            terms[r] += v * perm(e, a) * perm(l, b) * (1 if r else 4)
        for term, (blank, single) in zip(terms, out):
            z = term * mass * (-1) ** n
            for k in range(size):
                blank[k] += z
                single[k] -= n * z
                z *= c
    return out


@cache
def groups(e, l):
    out = defaultdict(int)
    for mask in product(range(2), repeat=4):
        r = sum(mask)
        a, b = 2 * sum(mask[:2]), 2 * sum(mask[2:])
        if a > e or b > l:
            continue
        val = 0
        for v in (0, 1):
            p = [
                1445 * (32 * (not v) + c + d * B)
                for c, d in [(30, 2), (28, 4), (24, 8), (16, 16)]
            ]
            z = (
                1445
                * perm(e, a)
                * perm(l, b)
                * (p[0] + p[1]) ** (e - a)
                * (p[2] + p[3]) ** (l - b)
            )
            for t, x in zip(mask, p):
                z *= 128 * 1445 * (16 * 1445 + x) if t else 2
            val += z * (1 if r else 4)

        out[r] += val
    return out


@cache
def weights(k, e, l):
    """Sum laneWeight by (due cardinality, min missing cardinality 2, s)."""
    result = []
    for r, v in groups(e, l).items():
        z = v * center(2, k)
        if e + l <= 5:
            blank, single = special(e, l)[r]
        for s in range(k + e + l + 1 - r):
            total = (z >> (768 * s)) & (B - 1)
            if e + l <= 5:
                empty = (blank[k] >> (512 * s)) & (R - 1)
                one = (single[k] >> (512 * s)) & (R - 1)
                many = total - empty - one
                assert many >= 0
            else:
                # collectAt charges the full coefficient once per mask above five lanes.
                one, many = 4 * total, 11 * total
            result.append((r, s, one, many))
    return result


def caps(q, panel):
    if not 6 <= q <= 28:
        raise ValueError("load outside 6..28")
    out = {}
    for c in range(q - 1):
        for k in range(c + 1):
            for e in range(c - k + 1):
                l = c - k - e
                live = due = 0
                for r, s, one, many in weights(k, e, l):
                    value = one * panel[r, 1, c, s] + many * panel[r, 2, c, s]
                    if r:
                        due += value
                    else:
                        live += value
                out[k, e, l, 0] = due + live
                out[k, e, l, 1] = due
    return out


def seed(q, caps):
    f = [[], []]
    for k in range(q + 1):
        for h in (0, 1):

            def test(y):
                return sum(
                    v
                    * 4096 ** (q - e - l)
                    * 23120 ** (q - k - e - l)
                    * caps.get((k, e, l, h), 0)
                    for (e, l), v in coefficients(16, 7, q, k, y).items()
                )

            f[h].append(ru(max(test(y) for y in range(min(2, q - k) + 1)), 34))
    return encode(f)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("load", type=int)
    parser.add_argument("panel", type=Path)
    args = parser.parse_args()
    panel = {}
    for r, f, c, s, v in json.loads(args.panel.read_text()):
        if type(v) is not int or v < 0 or f not in (1, 2) or (r, f, c, s) in panel:
            raise ValueError("invalid panel record")
        panel[r, f, c, s] = v
    print(hex(seed(args.load, caps(args.load, panel))))
