#!/usr/bin/env python3
"""Preflight the four digit sums and offer counts with exact integer arithmetic.

Run with --check to compare against the literal Lean rows. With no --check
the computation is independent of Lean, including for trial parameter sets.
"""

import argparse
import re
from collections import defaultdict
from fractions import Fraction
from math import ceil, prod
from pathlib import Path

SUMS = (435, 396, 434, 397)
OFFERS = (722181, 898520, 1090041, 1328199)
BITS = (19, 23, 28, 34)
LOSS = (Fraction(39, 2**36) + Fraction(1, 2**80),) + tuple(
    Fraction(1, 2**e) + Fraction(1, 2**86) for e in (33, 38, 44)
)
HITS = 2**24 // 131
Z = 1 + Fraction(29613885, 10**13)
SCALE = 2**80


def require(condition, message):
    if not condition:
        raise ValueError(message)


def visits(pairs, chain, depth):
    delay = 0 if chain < 4 else 2 if chain < 6 else 3
    offsets = (0, 2, 3, 5, 1, 4, 0, 2, 4) if pairs == 6 else (0, 2, 4, 5, 1, 3, 0, 3, 6)
    if depth >= delay:
        return (offsets[chain] + depth - delay) % pairs
    if delay == 3 and depth == 0:
        return pairs + 2
    return pairs + (depth - (delay - 2) + int(chain in (5, 7))) % 2


def check_first_visits(pairs, width):
    for i in range(9):
        seq = [visits(pairs, i, d) for d in range(width - 1)]
        offset = visits(pairs, i, 0 if i < 4 else 2 if i < 6 else 3)
        delay = 0 if i < 4 else 2 if i < 6 else 3
        for p in range(pairs + 3):
            if p < pairs:
                cap = delay + (p - offset) % pairs + 1
            elif not delay:
                cap = width
            elif p == pairs + 2:
                cap = width if delay == 2 else 1
            else:
                cap = delay - 1 + (p - pairs + int(i in (5, 7))) % 2
            require(cap == (seq.index(p) + 1 if p in seq else width), "bad first visit")


def census(widths, target):
    """Track visited pairs directly, independently of Lean's inclusion-exclusion.

    A state contains a vector of counts by sum, packed into 128-bit cells.
    Separate the start counts 0,1,2 and >=3. No coefficient can overflow.
    """
    require(0 <= target < 1200 and sum(widths) < 1200, "degree out of range")
    require(prod(widths) < 2**128, "count out of range")
    plain = len(widths) - 9
    pairs = (plain + 1) // 2
    check_first_visits(pairs, widths[-1])
    mask = (1 << (128 * (target + 1))) - 1
    states = {(0, 0): 1}
    for i, width in enumerate(widths):
        next_states = defaultdict(int)
        seen = 0
        for d in range(min(target + 1, width)):
            if i >= plain and d:
                seen |= 1 << visits(pairs, i - plain, d - 1)
            for (old, starts), vec in states.items():
                key = (old | seen, min(3, starts + int(d == width - 1)))
                next_states[key] += (vec << (128 * d)) & mask
        states = next_states
    full = (1 << (pairs + 3)) - 1
    counts = {key: vec >> (128 * target) for key, vec in states.items()}
    covered = [counts.get((full, n), 0) for n in range(4)]
    return sum(counts.values()), sum(covered), sum(covered[:3])


def half_table(widths, target):
    """Plain integer DP for all suffix counts, separate from the screen."""
    rows = [[1] + [0] * target]
    for width in reversed(widths):
        prev = rows[-1]
        rows.append([sum(prev[max(0, s - width + 1):s + 1]) for s in range(target + 1)])
    return rows[::-1]


def check_split(widths, target, nx):
    mid = (len(widths) + 1) // 2
    left, right = widths[:mid], widths[mid:]
    a, b = half_table(left, target), half_table(right, target)

    def half(ws, table, total, rank):
        out = []
        for w, row in zip(ws, table[1:]):
            for d in range(min(w, total + 1)):
                size = row[total - d]
                if rank < size:
                    total -= d
                    out.append(d)
                    break
                rank -= size
            else:
                raise ValueError("rank escaped digit block")
        require(total == rank == 0, "bad terminal digit")
        return out

    count = 0
    for s in range(target + 1):
        n, m = a[0][s], b[0][target - s]
        count += n * m
        if n * m:
            for k in (0, n * m - 1):
                x, y = divmod(k, m)
                word = half(left, a, s, x) + half(right, b, target - s, y)
                require(sum(word) == target and all(d < w for d, w in zip(word, widths)),
                        "split endpoint outside layer")
    require(count == nx, "split and screen disagree on the rank count")


def upper(x, k, n):
    if k == 0:
        return Fraction(1)
    t = upper(x, k - 1, n // 2)
    return Fraction(ceil(x ** (n % 2) * t * t * SCALE), SCALE)


def compute(layer, target, offers):
    w = (54, 43, 54, 43)[layer]
    widths = [w] * (21 + layer % 2)
    if layer == 3:
        widths[0] -= 1
    nx, ns, screened = census(widths, target)
    check_split(widths, target, nx)
    require(0 < screened <= ns <= nx, "invalid census")
    ct = 131 * 2**120 // nx
    require(0 < ct and HITS * nx * ct < 2**144, "carry capacity")
    p = Fraction(HITS * screened, 2**144)
    den = 1 - Z * (1 - p)
    require(0 < p <= 1 and den > 0, "offer multiplier undefined")
    sr = ceil(Z * p * 10**10 / den)
    require(0 <= offers < 2**21, "offer count outside 21-bit bound")
    stage = LOSS[layer] + upper(1 - p, 21, offers) + Fraction(nx - screened, nx) ** 14
    share = ceil(stage * 2**BITS[layer] * 10000)
    return target, offers, nx, ns, screened, ct, sr, share


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sums", nargs=4, type=int, default=SUMS)
    parser.add_argument("--offers", nargs=4, type=int, default=OFFERS)
    parser.add_argument("--check", action="store_true", help="compare with the Lean constants")
    args = parser.parse_args()
    print("layer sum offers all covering screened carries multiplier/1e10 share/10000")
    rows = [compute(i, s, n) for i, (s, n) in enumerate(zip(args.sums, args.offers))]
    for i, row in enumerate(rows):
        print(f"HT{i}", *row)
    require(all(row[-1] <= 10000 for row in rows), "stage exceeds its allowance")
    if args.check:
        source = Path(__file__).resolve().parents[1] / "src/Uniform2752ScreenCensus.lean"
        text = source.read_text(encoding="utf-8")
        records = re.findall(r"⟨([0-9,\s]+)⟩", text)
        actual = [tuple(map(int, r.split(","))) for r in records if r.count(",") == 7]
        require(rows == actual, "Lean stage data differ from the computed rows")
        print("All four rows match Lean.")


if __name__ == "__main__":
    main()
