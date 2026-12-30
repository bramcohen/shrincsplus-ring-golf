"""Replay RetainedContact2752 §9, keeping the two directed numerators.

From the repository root, run
python3 -I -B docs/reduction/scripts/RetainedQuoteReplay2752.py > quotes.jsonl
The extra two brackets use their own endpoint tariffs. The old (3,5]
is also retained to check the claimed replacement saving.
"""
import json
import sys
from fractions import Fraction
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early
import Uniform2754WorkerThreeLarge as large

B = early.blocks


def replay(u, q, weight):
    first = next(i for i, v in enumerate(early.prices.basic(u, q)) if v)
    assert B.ROUND == 2**200 and B.EXITS == (1, 2, 3, 5, 8, 13, 20, 33)
    pairs = list(zip((0, *B.EXITS[:-1]), B.EXITS, strict=True))
    if (u, q) == (32, 29):
        pairs.extend([(3, 4), (4, 5)])
    D = u**q * B.ROUND
    for middle in [True, False]:
        data = []
        for prev, end in pairs:
            for triple in [False, True]:
                slots = range(26, 36) if middle else range(first - 2 if triple else 0, 26)
                for j in slots:
                    r, rates, guard, fees, _, _ = early.prices.dated(u, q, end, j, triple)
                    if middle:
                        guard = tuple(g + large.extra(j, triple) for g in guard)
                    assert 0 < min(guard) <= max(guard) < 2048
                    front = early.sieve.upper(q, r, max(0, first-j-1), triple)
                    args = (rates, guard, fees), B.mix(j, front)
                    hi = B.value(u, q, j, end, True, *args)
                    lo = B.value(u, q, j, prev, False, *args) if prev else 0
                    assert 0 <= lo <= hi
                    data.append([prev, end, j, int(triple), hi, lo])
        spill = Fraction(0) if middle else B.spill(u, q)
        sums = {p: sum(h-l for a, e, _, _, h, l in data if p == (a, e)) for p in pairs}
        total = sum(sums[p] for p in pairs[:8])
        old = weight * (spill + Fraction(total, D))
        new = old
        if (u, q) == (32, 29):
            new += weight * Fraction(sums[3, 4] + sums[4, 5] - sums[3, 5], D)
        yield dict(u=u, q=q, middle=middle, old=ceil(old), new=ceil(new), cases=data)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    weights = early.weights()
    for q in range(29, 46):
        for u in (32, 16, 64):
            for record in replay(u, q, weights[u, q]):
                print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
