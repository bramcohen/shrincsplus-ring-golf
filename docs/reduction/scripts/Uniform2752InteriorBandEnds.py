"""Check whether the sieve is monotone in r and whether band ends dominate their bands.

For every q in 4..28 and r in 0..2q+4 this evaluates the original sieve, as
Uniform2752InteriorGrid uses it, and prints:

* every adjacent step r -> r+1 that lowers some component, with the number of
  components lowered and the largest ratio old/new;
* every tuned band of Uniform2752InteriorGrid.endpoints(q, False) whose end is
  not the componentwise maximum of the band, with the r values not dominated.

Run from the repository root: python3 -IB docs/reduction/scripts/Uniform2752InteriorBandEnds.py
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorGrid as grid


def le(a, b):
    return all(x <= y for pa, pb in zip(a, b, strict=True) for x, y in zip(pa, pb, strict=True))


def main():
    vals = {(q, r): grid.original(q, r) for q in range(4, 29) for r in range(2 * q + 5)}
    print("points", len(vals))
    steps = []
    for q in range(4, 29):
        for r in range(2 * q + 4):
            a, b = vals[q, r], vals[q, r + 1]
            if not le(a, b):
                down = [(x, y) for pa, pb in zip(a, b) for x, y in zip(pa, pb) if x > y]
                ratio = max(x / max(1, y) for x, y in down)
                steps.append((q, r))
                print("step q %d r %d -> %d components %d max_ratio %.4f" % (q, r, r + 1, len(down), ratio))
    print("decreasing steps", len(steps))
    bands = bad = 0
    for q in range(4, 29):
        lo = 0
        for hi in grid.endpoints(q, False):
            bands += 1
            inside = [r for r, s in ((r, (q, r)) for r in range(lo, hi)) if s in steps]
            miss = [r for r in range(lo, hi) if not le(vals[q, r], vals[q, hi])]
            extra = grid.EXTRA[False].get(q, ())
            covered = all(any(le(vals[q, r], vals[q, x]) for x in (hi, *extra) if lo <= x <= hi) for r in miss)
            status = "end" if not miss else ("extra" if covered else "FAIL")
            bad += bool(miss)
            print("band q %d [%d,%d] %s inside_steps %s not_dominated %s" % (q, lo, hi, status, inside, miss))
            lo = hi + 1
    print("bands", bands, "end_dominated", bands - bad, "need_extra", bad)


if __name__ == "__main__":
    main()
