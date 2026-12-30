"""Evaluate the final sum one destination count at a time across all widths."""
import argparse
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from RetainNumerators2752 import read, refined, tables, terminal_fees

WIDTHS = (16, 32, 64)


def panel(q, c, states):
    minimum, collect = terminal_fees(q)
    assert c <= q - minimum
    bits = 16 * q
    mask = (1 << bits) - 1
    partial = [[0] * (c + 1) for _ in WIDTHS]
    for (off, k, x, y, z, tx, ty, tz), masses in states.items():
        r = c - k
        n = q - k - x
        if not 0 <= r <= n:
            continue
        word = refined(16, 7, n, y, z, ty, tz, q)
        subtotal = 0
        for e in range(r + 1):
            l = r - e
            g = (word >> (bits * (e + (q + 1) * l))) & mask
            if g:
                subtotal += g * collect(k, e, l, off, x, y, z, tx, ty, tz)
        if subtotal:
            for row, mass in zip(partial, masses, strict=True):
                row[r] += mass * subtotal
    return [23120 ** (q - c) * sum(a * 4096 ** (q - r) for r, a in enumerate(row))
            for row in partial]


def check(q, upper):
    states = {}
    for i, u in enumerate(WIDTHS):
        for key, mass in tables(q, u).items():
            states.setdefault(key, [0] * len(WIDTHS))[i] = mass
    minimum, _ = terminal_fees(q)
    totals = [0] * len(WIDTHS)
    for c in range(q - minimum + 1):
        for i, value in enumerate(panel(q, c, states)):
            totals[i] += value
        print("panel", c, "complete", flush=True)
    for u, score, (m, e) in zip(WIDTHS, totals, upper[q], strict=True):
        gap = (m << e) - score
        assert score > 0 and gap >= 0
        print("load", q, "width", u, "gap bits", gap.bit_length(), "numerator", score, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6, 18))
    parser.add_argument("--bills", type=Path, default=here / "Uniform2754WorkerThreeWalkBill2752.py")
    args = parser.parse_args()
    check(args.q, read(args.bills))
