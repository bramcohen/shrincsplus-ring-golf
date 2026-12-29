"""Audit the sweep ceilings and reprice the two closest rows forwards."""

from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import deep_sweep_forward as audit


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    text = (ROOT / "src/Uniform2752LargePortTotals.lean").read_text()
    section = text.split("def sweepTicks ", 1)[1].split("if q < 46", 1)[0]
    tables = [
        list(map(int, row.split(",")))
        for row in re.findall(r"\[([0-9,\s]+)\]", section)
    ]
    assert list(map(len, tables)) == [23, 27, 28]
    weights = audit.early.weights()
    margins = {}
    savings = {}
    for k, table in enumerate(tables):
        u = 16 << k
        for q, cap in enumerate(table, 46):
            upper = audit.sw.bound(u, q, False)
            ticks = weights[u, q] * upper
            assert ceil(ticks) == cap and ticks < cap
            # The two rows at 5 cancel at the upper cap. Keep the same
            # direction at the lower cap when computing the difference.
            saving = weights[u, q] * (
                audit.sw.valued(u, q, 5, 4, -1) - audit.sw.valued(u, q, 5, 3, -1)
                - audit.sw.valued(u, q, 4, 4, 1) + audit.sw.valued(u, q, 4, 3, -1)
            )
            audit.sw.layers.cache_clear()
            assert saving > 0, (u, q, saving)
            savings[u, q] = saving
            margins[u, q] = (cap - ticks, (cap - ticks) / cap)
    assert set(margins) == {pair for pair in weights if pair[1] >= 46}
    closest = [min(margins, key=lambda p: margins[p][i]) for i in (0, 1)]
    assert closest == [(16, 48), (32, 47)]
    for i in (0, 1):
        def revised(pair):
            gap, frac = margins[pair]
            return (gap + savings[pair]) * (frac / gap if i else 1)
        pair = min(margins, key=revised)
        print("minimum", i, pair, floor(revised(pair) * 10**12))
    audit.geometry()
    for u, q in closest:
        w = weights[u, q]
        total = audit.sw.spill(u, q)
        spread = Fraction()
        previous = 0
        for e in (1, 2, 3, 4, 5, 8, 13, 20, 29):
            def cumulative(limit, direction):
                return audit.sw.valued(u, q, e, limit, direction) if limit else 0

            lo = cumulative(e, -1) - cumulative(previous, 1)
            hi = cumulative(e, 1) - cumulative(previous, -1)
            amount = audit.forward(u, q, e, previous)
            assert max(0, lo) <= amount <= hi
            total += amount
            spread += hi - lo
            previous = e
        cap = tables[(u // 16).bit_length() - 1][q - 46]
        gap = margins[u, q][0] + savings[u, q]
        assert gap <= cap - w * total <= gap + w * spread
        assert w * spread < Fraction(1, 10**22)
        print(u, q, cap, floor(savings[u, q] * 10**12), floor(gap * 10**12), ceil(w * spread * 10**25))
        audit.sw.layers.cache_clear()


if __name__ == "__main__":
    main()
