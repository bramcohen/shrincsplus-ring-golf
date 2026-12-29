"""Check the forward-unit conversion of the 69 corrected Walk prices."""

import argparse
import ast
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, weight


def convert(q, u, pair):
    m, e = pair
    z = Fraction((m << e) * deck(u, 7, q), deck(u, 1, q))
    rate = weight(u, q) * 10**9 / ((1 << 192) * deck(u, 7, q))
    ticks = ceil(rate * z)
    cap = int(ticks / rate)
    shift = max(0, cap.bit_length() - 48)
    compact = (cap >> shift) << shift
    assert z <= compact <= cap
    assert rate * cap <= ticks < rate * (cap + 1)
    return ticks, compact / z - 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bills", type=Path, default=HERE / "Uniform2754WorkerThreeWalkBill2752.py")
    args = p.parse_args()
    tree = ast.parse(args.bills.read_text())
    data = ast.literal_eval(next(t.value for t in tree.body if isinstance(t, ast.Assign)
                                 and isinstance(t.targets[0], ast.Name) and t.targets[0].id == "UPPER"))
    assert set(data) == set(range(6, 29))
    total, margins = 0, []
    for q in range(6, 29):
        row = []
        for u, pair in zip(WIDTHS, data[q], strict=True):
            tick, margin = convert(q, u, pair)
            row.append(tick)
            margins.append((margin, q, u))
        print(q, tuple(row), sum(row))
        total += sum(row)
    assert total == 113464697411
    assert total + 350957700 + 54626071 + 976935797 == 114847216979
    margin, q, u = min(margins)
    print("ticks", total, "minimum compact relative margin", float(margin), "at", q, u)


if __name__ == "__main__":
    main()
