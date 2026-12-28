"""Count distinct column products in the shared direct suffix, including zero weights."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_shared import S, replay, solve


def counts(n, deck):
    columns = set()
    vectors = set()
    occurrences = 0
    rows = 0

    def visit(b, kind, key, value):
        nonlocal occurrences, rows
        if not 2 <= b < 10 or kind:
            return
        i, age, h, x, y, z, tag = key
        rows += 1
        for d in range(min(10 - h, n - h - x) + 1):
            a = h + d
            carry = S.carry(n, b, age, x, y, z, tag, a)
            vectors.add((b, a, carry))
            columns.add((b, i, h, d, carry))
            occurrences += d + 1

    # Only the three openings without checkpoint rounding need to be evaluated.
    it = solve(n, deck, [0] * 11, visit)
    for _ in range(3):
        bits, _, _ = next(it)
        assert bits == 0
    distinct = sum(d + 1 for _, _, _, d, _ in columns)
    return rows, len(vectors), len(columns), occurrences, distinct


def main():
    deck = replay.R.generate(verify=True)
    data = [counts(n, deck) for n in replay.LOADS]
    totals = tuple(map(sum, zip(*data, strict=True)))
    print("Fine rows, vectors, groups, products, distinct products", *totals)
    assert totals == (1209546, 141059, 730582, 55634220, 1857386)


if __name__ == "__main__":
    main()
