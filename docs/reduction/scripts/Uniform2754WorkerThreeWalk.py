"""Evaluate the eight terminal stages for loads three through twenty-eight."""
import argparse
import gc
import sys
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import sha256
from math import ceil, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import policy_bytes
from Uniform2754WorkerThreeSixFlow import incoming, young
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, scale, weight
from Uniform2754WorkerThreeSixPrefix import D, streams
from Uniform2754WorkerThreeSixRank import group, kind
from Uniform2754WorkerThreeWalkFees import terminal_fees


@cache
def terms(a, k, e, l, i, j):
    """Output flag, new follower count, new tag and multiplicity."""
    out = []
    for h in range(2):
        for t, values in enumerate(group(a, k, e, l, i, h)):
            if t < 2 and not j and not h:
                continue
            for s, n in enumerate(values):
                if n:
                    out.append((h, s, 0 if s == k + e + l else t, n))
    return out


def evaluate(q):
    print("load", q, "policy", sha256(policy_bytes(q)).hexdigest(), flush=True)
    minimum, collect = terminal_fees(q)
    bits = 16 * q
    mask = (1 << bits) - 1

    @cache
    def entrants(u, b, k, x, y, z, ty, tz):
        n = q - k - x
        packed = incoming(u, b, n, y, z, ty, tz, q, bits)
        rows = []
        for l in range(n + 1):
            for e in range(n - l + 1):
                g = (packed >> (bits * (e + (q + 1) * l))) & mask
                if g:
                    rows.append((e, l, g))
        return rows

    @cache
    def end(off, k, x, y, z, tx, ty, tz):
        value = 0
        for e, l, g in entrants(16, 7, k, x, y, z, ty, tz):
            if k + e + l <= q - minimum:
                price = collect(k, e, l, off, x, y, z, tx, ty, tz)
                value += g * 4096 ** (q - e - l) * 23120 ** (q - k - e - l) * price
        return value

    @lru_cache(maxsize=400000)
    def block(u, b, k, x, tx, rem, ty, i, j, e, l):
        den, _ = scale(u, b)
        radix = 255 if b < 2 else 1445
        c = k + e + l
        coeff = den ** (q - e - l) * (16 * radix) ** (q - c)
        return coeff * sum(
            v
            * walk(
                u if b < 4 else 16, b + 1, h, s, c - s, x, rem, t, tx, ty if rem else 0
            )
            for h, s, t, v in terms(kind(u, b), k, e, l, i, j)
        )

    def line(u, b, k, x, y, tx, ty, i, j, rows):
        return sum(
            g * block(u, b, k, x, tx, min(y, q - x - k - e - l), ty, i, j, e, l)
            for e, l, g in rows
        )

    @cache
    def walk(u, b, i, k, x, y, z, tx, ty, tz):
        if b == 7:
            return end(i, k, x, y, z, tx, ty, tz)
        rows = entrants(u, b, k, x, y, z, ty, tz)
        return line(u, b, k, x, y, tx, ty, i, True, rows)

    def stage(u, b, w):
        total = 0
        for k, x, y, tx, ty, z, width in young(u, b, w, q):
            rows = []
            for l in range(q - k - x + 1):
                for e in range(q - k - x - l + 1):
                    g = (z >> (width * (e + (q + 1) * l))) & ((1 << width) - 1)
                    if g:
                        rows.append((e, l, g))
            total += line(u, b, k, x, y, tx, ty, 0, 0, rows)
        return Fraction(total, D * deck(u, b, q))

    def prices(u):
        w = list(streams(u, q))
        z = sum(v * end(2, *state) for state, v in w[6].items())
        initial = Fraction(z, D * deck(u, 7, q))
        root = sum(
            comb(q, k)
            * (u - 1) ** (q - k)
            * line(u, 0, k, 0, 0, 0, 0, 0, 0, [(0, 0, 1)])
            for k in range(q + 1)
        )
        assert root == 0
        return (
            [initial]
            + [stage(u, b, w[b - 1]) for b in range(6, 0, -1)]
            + [Fraction(root, u**q * deck(u, 0, q))]
        )

    total = 0
    digest = sha256()
    for u in WIDTHS:
        row = []
        for p, value in enumerate(prices(u)):
            cost = weight(u, q) * value
            assert cost >= 0
            row.append(ceil(10**9 * cost))
            digest.update(
                f"{q} {u} {p} {cost.numerator:x} {cost.denominator:x}\n".encode("ascii")
            )
        print("stages", u, *row, "sum", sum(row), flush=True)
        total += sum(row)
        block.cache_clear()
        walk.cache_clear()
        entrants.cache_clear()
    print("costs", digest.hexdigest())
    print("load", q, "total", total, flush=True)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loads", nargs="*", type=int, metavar="Q")
    args = parser.parse_args()
    loads = args.loads or list(range(3, 10))
    if len(set(loads)) != len(loads) or not all(3 <= q <= 28 for q in loads):
        parser.error("Choose distinct loads between three and twenty-eight")
    total = 0
    for q in loads:
        total += evaluate(q)
        gc.collect()
    print("total in billionths of a micro-unit", total)


if __name__ == "__main__":
    main()
