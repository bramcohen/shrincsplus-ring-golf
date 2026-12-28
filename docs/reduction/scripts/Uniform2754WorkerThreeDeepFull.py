"""Unrestricted early and middle sums for the trivial cover in top2752'.

The short run replaces one bracket in the published backward totals.
--full also reconstructs those totals from all 51 pairs of physical loads.
Use Python 3.11 or later with assertions enabled.
"""

import argparse
import sys
from fractions import Fraction
from math import ceil, comb, floor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyCheck as check
import Uniform2754WorkerThreeLarge as large

early = large.early
blocks = large.blocks
PAIR = (32, 29)
ORIGINAL = (390_492_639, 9_286_386)
CAPS = (390_189_042, 9_286_386)


def atom(length):
    # Largest mass of one residue of a consecutive interval modulo 2049.
    return Fraction((length + 2048) // 2049, length)


def check_contacts():
    # In the interval of length 512 neither D nor the following O can occur.
    for x in range(512):
        for bit in (0, 1):
            d = x + 1024 + (1 - bit)
            o = 2 * x + bit + 1024 + (2 if bit == 0 else -1)
            assert d % 2049 >= 512 and o % 2049 >= 1024

    for u, t in ((16, 5), (32, 4), (64, 3)):
        assert u * 2**t == 512
        for s in range(8, 45, 4):
            assert atom(u * 2**s) <= Fraction(1, 2048)
            if s <= 12:
                # After the 13 centers, one of C, D at 24 or O at 25.
                assert 2 * atom(2 ** (24 - s)) + atom(2 ** (25 - s)) <= Fraction(1, 512)
            else:
                # A center at t before the 13 centers, possibly the same label.
                assert atom(2 ** (s - t)) <= Fraction(1, 2048)


def middle_spill(weights):
    total = Fraction()
    for (u, q), weight in weights.items():
        centers = Fraction(10 * comb(q, 13), 2048**13)
        other = (
            Fraction(comb(q, 34), u**34)
            + Fraction(comb(q, 19), (16 * u) ** 19)
            + Fraction(11 * comb(q, 15), 1024**15)
        )
        assert centers + other == blocks.spill(u, q)
        total += weight * (other + centers * Fraction(q, 512))
    return ceil(total)


def bracket(middle, previous, limit, weight):
    u, q = PAIR
    backward = 0
    forward = Fraction()
    cases = 0
    first = next(t for t, x in enumerate(early.prices.basic(u, q)) if x)
    assert first == 6
    for triple in (True, False):
        start = first - 2 if triple else 0
        for j in (range(26, 36) if middle else range(start, 26)):
            r, rates, guard, costs, _, _ = early.prices.dated(u, q, limit, j, triple)
            if middle:
                guard = tuple(g + large.extra(j, triple) for g in guard)
            assert 0 < min(guard) <= max(guard) < 2048
            front = early.sieve.upper(q, r, max(0, first - j - 1), triple)
            prices = rates, guard, costs
            backward += blocks.bracket(u, q, j, limit, previous, *prices, front)
            forward += check.advance(u, q, j, previous, limit, prices, front)
            cases += 1
    assert cases == (20 if middle else 48)
    amount = weight * Fraction(backward, u**q * blocks.ROUND)
    assert abs(amount - weight * forward) < Fraction(1, 10**12)
    print(
        "middle" if middle else "early",
        previous,
        limit,
        cases,
        floor(amount * 10**6),
        ceil(amount * 10**6),
    )
    return amount


def saving(middle, weight):
    # Subtract the old computed upper quote only from the same calculation.
    old = bracket(middle, 3, 5, weight)
    new = bracket(middle, 3, 4, weight) + bracket(middle, 4, 5, weight)
    return floor(old - new)


def baseline(weights):
    low = mid = 0
    for (u, q), weight in sorted(weights.items()):
        low += ceil(weight * early.low(u, q, False))
        mid += ceil(weight * sum(large.middle_row(u, q)))
        print("through", u, q, low, mid, flush=True)
    assert (low, mid) == ORIGINAL


def run(full):
    weights = {k: v for k, v in early.weights().items() if k[1] < 46}
    assert set(weights) == {(u, q) for u in (16, 32, 64) for q in range(29, 46)}
    assert blocks.EXITS == (1, 2, 3, 5, 8, 13, 20, 33)
    check_contacts()
    early.check_sites()
    large.check()
    if full:
        baseline(weights)
    spill = middle_spill(weights)
    gains = tuple(saving(middle, weights[PAIR]) for middle in (False, True))
    bounds = ORIGINAL[0] - gains[0], ORIGINAL[1] - gains[1] + spill
    room = tuple(cap - value for cap, value in zip(CAPS, bounds, strict=True))
    print("savings", *gains, "middle spill", spill)
    print("rest and hm", *bounds, "room", *room)
    assert gains == (1_518_252, 29_459) and spill == 21_242
    assert min(room) >= 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="recompute both original sums")
    run(parser.parse_args().full)
