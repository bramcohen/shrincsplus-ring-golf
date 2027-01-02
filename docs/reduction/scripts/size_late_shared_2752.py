"""Test geometric sharing at every modeled Sat stage on loads seven to nine."""
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb
from pathlib import Path
import re
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_late_exact_2752 import I, S, bound, common, read_banks, read_level, replay, source


def envelope(deck, slope, loads=range(7, 10), taper=False):
    counts = [0, 0]

    def phase(u, b, following):
        rate = 1 + (slope-1)*Q(10-b, 10) if taper else slope
        factors = {n: 2**(38*n-151)*rate**(n-7) for n in loads}
        tab = {n: S.advance(n, u, b, deck, following[n] if following else None)
               for n in loads}

        @cache
        def shared(kind, args):
            lower = args[1] if kind else sum(args[2:6])
            counts[0] += 1
            counts[1] += sum(n >= lower for n in loads)
            return max(tab[n][kind](*args)/factors[n] for n in loads if n >= lower)

        def at(n, kind):
            @cache
            def get(*args):
                return ceil(shared(kind, args)*factors[n])
            return get
        return {n: (at(n, 0), at(n, 1)) for n in loads}

    suffix = None
    for b in range(10, 1, -1):
        suffix = phase(16, b, suffix)
    w = replay.E.weights(tuple((k, n) for k in range(3) for n in loads))
    costs = []
    for u in (16, 32, 64):
        pages = phase(u, 0, phase(u, 1, suffix))
        for n in loads:
            num = sum(comb(n, k)*(u-1)**(n-k)*pages[n][0](0, 3, k, 0, 0, 0, 0)
                      for k in range(n+1))
            den = u**n * 4096**n * 4 * replay.R.T.WORD**(n+1) * 2**72 * 2048**n
            costs.append(ceil(w[u, n]*num/den))
    print("slope", slope, "states and evaluations", counts, "ticks", costs, sum(costs))


def main():
    fees = source("LateDirectSixFees").split("def ticks")[1]
    ticks = [list(map(int, row.split(",")))[6:9] for row in re.findall(r"\| [012] => \[([^\]]+)\]", fees)]
    print("reference", ticks, sum(map(sum, ticks)))
    deck = read_banks()
    with patch.object(I.V.T, "level", read_level()), patch.object(I, "prices", common.prices), \
            patch.object(common, "mass", bound):
        for a in (Q(1), Q(2)):
            envelope(deck, a)


if __name__ == "__main__":
    main()
