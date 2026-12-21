"""Generate the nonzero charges for one Backward.integerEntry.

The stop is measured from the chosen side's origin. On the right use
2048 - length - start, and keep source indices in reflected coordinates.
Missing charges are zero. The scale is shared by both sides of a bill.
"""
import argparse
from bisect import bisect_left
from fractions import Fraction
import json


def cutoff(length, height, cap, stop, j, x):
    remaining, paid = cap, 0
    for i in range(height):
        span = 1 << (11+i-j)
        rate = 1 << max(j-i, 0)
        width = (length << i)+1
        start = (((2*x-1) << (10-j+i)) - (stop << i) - 1024) % 2049
        hits = (width if span >= 2049 else
                min(max(0, width-start), span) + min(width, max(0, start+span-2049)))
        if hits >= remaining or rate == 1:
            return i, paid + remaining*rate
        paid += hits*rate
        remaining -= hits
    return height, paid


def basic(j, x, price):
    if j == 10:
        d = min(x, 1024-x)
        if d < 512:
            return price + min(Fraction(1, 24), Fraction(1, 2 << d.bit_length()))
    if j < 10 and x in (0, 1 << j):
        return price*max(1, Fraction(24, 1 << (10-j)))
    return price


def witness(minimum, length, height, cap, price, stop, right, scale):
    if not (0 <= minimum <= 10 and 1 <= length <= 2048 and
            0 <= height <= max(0, 10-(length-1).bit_length()) and
            cap >= 0 and price > 0 and 0 <= stop <= 2048-length and scale > 0):
        raise ValueError("invalid grid, price, cap, stop or scale")
    gap = length if right else length-1
    outgoing = [[] for _ in range(stop)]
    cuts = []
    for j in range(minimum, 11):
        for x in range((1 << j)+1):
            left = max(0, (2*x-1) << (10-j))
            end = min(2048, (2*x+1) << (10-j))
            if end > stop:
                continue
            a, units = cutoff(length, height, cap, stop, j, x)
            if a:
                cuts.append([j, x, a])
            fee = basic(j, x, price)*(1+Fraction(units, 2048)/price)
            for r in range(max(0, left-gap), end):
                outgoing[r].append((left, end, j, x, fee.numerator, fee.denominator))

    table = {}
    arcs = []

    def value(r, a):
        if r == stop:
            return scale
        starts, totals = table[r]
        return totals[bisect_left(starts, a)]

    for r in reversed(range(stop)):
        starts, totals = [], [0]
        for left, end, j, x, num, den in sorted(outgoing[r], reverse=True):
            amount = -(-num*value(end, r+gap+1)//den)
            if amount:
                arcs.append([r, j, x, amount])
                starts.append(left)
                totals.append(totals[-1]+amount)
        table[r] = starts[::-1], totals[::-1]
    return dict(minimum=minimum, length=length, height=height, cap=cap,
                price=str(price), stop=stop, right=right, scale=scale,
                cuts=cuts, arcs=arcs, value=value(0, 0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("minimum", "length", "height", "cap", "stop"):
        parser.add_argument(key, type=int)
    parser.add_argument("price", type=Fraction)
    parser.add_argument("--right", action="store_true")
    parser.add_argument("--scale", type=int, default=1 << 256)
    print(json.dumps(witness(**vars(parser.parse_args())), separators=(",", ":")))
