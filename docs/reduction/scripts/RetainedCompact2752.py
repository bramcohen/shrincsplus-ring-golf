"""Exact directed-pair checks for the extra endpoint at width 32 and load 29.

Run python3 -I -B docs/reduction/scripts/RetainedCompact2752.py
Optionally pass the JSON lines file from RetainedQuoteReplay2752.py.
"""
import argparse
import json
import sys
from fractions import Fraction
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainedQuoteReplay2752 import B, early, replay

ENDS = (1, 2, 3, 4, 5, 8, 13, 20, 33)
PREVIOUS = dict(zip(ENDS, (0, *ENDS[:-1]), strict=True))
D = 32**29 * 2**200


def active(row):
    mid = row["middle"]
    dates = range(26, 36) if mid else range(26)
    expected = [(e, j, b) for e in ENDS for j in dates for b in (0, 1) if not b or j >= 4]
    table = {}
    for a, e, j, b, h, l in row["cases"]:
        if (a, e) == (3, 5):
            continue
        key = e, j, b
        assert a == PREVIOUS[e] and key not in table
        assert 0 <= l <= h and (e != 1 or l == 0)
        table[key] = (h, l)
    assert sorted(table) == expected
    return [table[key] for key in expected]


def check(row, w, *, report=True):
    mid = row["middle"]
    target = 1367699 if mid else 46833664
    spill = 0 if mid else B.spill(32, 29)
    pairs = active(row)
    upper, lower = map(sum, zip(*pairs))
    deltas = [h - l for h, l in pairs]
    top = sum(deltas)
    assert top == upper - lower and w > 0
    value = w * (Fraction(top, D) + spill)
    tight = target if mid else target - 1
    assert tight - 1 < value <= tight
    assert ceil(value) == row["new"]
    # Check the two adjacent integer thresholds without converting to floats.
    for t in (tight - 1, tight, target):
        cap = D * (t / w - spill)
        assert (top * cap.denominator <= cap.numerator) == (t >= tight)
    if not report:
        return deltas
    print("middle" if mid else "early", len(pairs), "upper", upper, "lower", lower)
    print("delta", top, "ceiling", tight, "target", target)
    print("millionths", int(value * 10**6), ceil(value * 10**6))
    return deltas


def emit(rows):
    for row in sorted(rows, key=lambda r: r["middle"]):
        mid = row["middle"]
        name = "middle" if mid else "early"
        dates = range(26, 36) if mid else range(26)
        keys = [(e, j, b) for e in ENDS for j in dates for b in (0, 1) if not b or j >= 4]
        values = [f"    ⟨{e},{j},{str(bool(b)).lower()},{h-l}⟩"
                  for (e, j, b), (h, l) in zip(keys, active(row), strict=True)]
        print(f"def {name} : List Item := [")
        print(",\n".join(values) + "]")
        print()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", nargs="?", type=Path)
    parser.add_argument("--lean", action="store_true", help="print both Lean lists")
    args = parser.parse_args()
    w = early.weights()[32, 29]
    if args.cache:
        with args.cache.open() as f:
            rows = [r for r in map(json.loads, f) if (r["u"], r["q"]) == (32, 29)]
    else:
        rows = list(replay(32, 29, w))
    assert sorted(r["middle"] for r in rows) == [False, True]
    data = [check(r, w, report=not args.lean) for r in sorted(rows, key=lambda r: r["middle"])]
    if args.lean:
        emit(rows)
        return
    print("decimal bytes", len(json.dumps(data, separators=(",", ":")).encode()))
    print("packed bytes", sum((v.bit_length() + 7) // 8 for band in data for v in band))


if __name__ == "__main__":
    main()
