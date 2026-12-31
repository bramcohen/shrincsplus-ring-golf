"""Check the arrival field cap and the terminal domain on every selected band."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2752InteriorBandTicks as T


def main():
    plan = T.load(HERE.parents[2] / "src" / "Uniform2752InteriorBandPlan.lean")
    n = largest = 0
    guards = set()
    for (u, q, j, branch), digit in plan:
        for e in T.frozen.caps(q, digit):
            p = T.F.P.rates(u, q, e, j, bool(branch), cover_price=T.F.price)
            assert len(p.arrivals) == 4 and all(len(a) == 44 for a in p.arrivals)
            largest = max(largest, max(map(max, p.arrivals)))
            guards.update(p.guard)
            n += 1
    print(n, largest, min(guards), max(guards), len(guards))
    assert n == 9704 and largest <= 65536
    assert guards <= set(range(18, 175))


if __name__ == "__main__":
    main()
