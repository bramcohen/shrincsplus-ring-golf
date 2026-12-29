"""Independent input and emitted-row probes for the first block at load six."""

import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import digits, kind, scale, streams, terms, young


def check(u):
    q, b = 6, 1
    entries = list(young(u, b, next(streams(u, q)), q))
    rows = defaultdict(Counter)
    for k, x, y, a, t, word, bits in entries:
        for e, l, weight in digits(word, q - k - x, q, bits):
            rem = min(y, q - k - x - e - l)
            rows[k, x, a, rem, t if rem else 0, e + l][e] += weight
    sizes = (len(entries), sum(map(len, rows.values())), len(rows))
    assert sizes == (27, 182, 77)
    mass = sum(sum(v.values()) for v in rows.values())
    print(u, sizes, mass)
    if u == 16:
        assert mass == 541105141469824448842434498893183979235513474480020810938888279
        row = rows[1, 0, 0, 0, 0, 1]
        assert row[0] == row[1]
        den, _ = scale(u, b)
        emitted = sum(
            row[e] * coeff
            for e in range(2)
            for _, _, _, coeff in terms(kind(u, b), 1, e, 1 - e, 0, 0)
        )
        print("one row", row[0], emitted * den**5 * (16 * 255)**4)


if __name__ == "__main__":
    for width in (16, 32, 64):
        check(width)
