"""Bound the fourth terminal pool with the existing prefix pool and round levels."""

from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_invoice_cut import I, prices, replay, rounded, solve
from late_direct_round_rates import quantized

LEVEL_BITS = 16


def reuse(deck):
    upper = rounded(deck)
    count = 0
    for key, terms in upper[9].pool.items():
        if sum(key[1:]) < 9:
            continue
        cap = {s: 2*v for o, s, v in upper[5].pool.get(key, ()) if o}
        assert all(o == 0 and v <= cap.get(s, 0) for o, s, v in terms)
        count += len(terms)
        upper[9].pool[key] = [(0, s, v) for s, v in cap.items()]
    print("Replaced pool codes", count)
    return upper


def main(deck):
    _, caps, units = replay.costs()
    upper = reuse(deck)
    exact = I.V.T.level

    @cache
    def level(j, d, a, r):
        x = exact(j, d, a, r)
        if not x:
            return 0
        y = quantized(x, LEVEL_BITS)
        assert x <= y < 2**224
        return y

    high = cells = 0
    worst = Fraction(0)
    with patch.object(I, "prices", prices), patch.object(I.V.T, "level", level):
        for n in range(7, 29):
            amounts, _, _ = solve(n, upper)
            ratio = max(Fraction(x, caps[u, n]) for u, x in amounts.items())
            worst = max(worst, ratio)
            high += sum(ceil(units[u, n]*x) for u, x in amounts.items())
            cells += len(amounts)
            print(n, "margin ppm", (1-ratio)*10**6//1, flush=True)
        for j in range(32, 44):
            for d in I.V.T.degrees(j):
                for a in range(29-d):
                    for r in range(29-d-a):
                        level(j, d, a, r)
    total = high + 16_334_585 + 89_609_654 + 384_789_314
    print("Levels", level.cache_info().currsize, "worst ppm", (1-worst)*10**6//1,
          "high", high, "total", total, "spare", 1144*2**20-total)
    assert cells == 66 and worst < 1 and total <= 1144*2**20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
