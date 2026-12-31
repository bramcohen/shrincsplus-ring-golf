"""Compare retaining, deleting and joining selected exit brackets at width 32, load 29."""

from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainedH12752 as h


def brackets():
    weight = h.row_weights()[32, 29]
    for index in reversed(range(len(h.SPLIT))):
        end = h.SPLIT[index]
        prev = ((0,) + h.SPLIT[:index])[-3:]
        totals = {p: [0, 0] for p in prev}
        rates_used = set()
        for triple in (False, True):
            for j in range(4 if triple else 0, 36):
                r, rates, guard, costs, _, _ = h.early.prices.dated(32, 29, end, j, triple)
                if not triple:
                    rates_used.add(r)
                if j >= 26:
                    guard = tuple(x + h.large.extra(j, triple) for x in guard)
                front = h.early.sieve.upper(29, r, max(0, 5-j), triple)
                if any(front):
                    for p in prev:
                        charge = h.forward.advance(32, 29, j, p, end, (rates, guard, costs), front)
                        totals[p][j >= 26] += weight * charge
        for p, (x, y) in totals.items():
            yield (p, end, h.floor(x*10**6), h.ceil(x*10**6),
                   h.floor(y*10**6), h.ceil(y*10**6), *sorted(rates_used))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    digest = sha256()
    for row in brackets():
        digest.update(h.line(*row))
        print(*row, flush=True)
    assert digest.hexdigest() == '894dd3307df740a887735850d7317a4f47345c5398d5a200eaa646bbdbaef8a5'
