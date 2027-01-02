"""Estimate the Late page cost of 8-bit significands with upward rounding."""
from collections import Counter
from functools import cache
from math import ceil, comb
from pathlib import Path
import re
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_late_exact_2752 import I, S, bound, common, read_banks, read_level, replay, source


def solve(n, deck, counts):
    unit = 1 << (38*n-151)

    def phase(u, b, following):
        def wrap(f):
            @cache
            def rounded(*args):
                x, rem = divmod(f(*args), unit)
                assert x > 0 and rem == 0
                shift = max(0, (x-1).bit_length()-8)
                code = ((x-1) >> shift) + 1
                assert code <= 256 and (code >= 129 or not shift)
                counts[shift, code] += 1
                return (code << shift)*unit
            return rounded
        return tuple(wrap(f) for f in S.advance(n, u, b, deck, following))

    suffix = None
    for b in range(10, 1, -1):
        suffix = phase(16, b, suffix)
    result = []
    for u in (16, 32, 64):
        page = phase(u, 0, phase(u, 1, suffix))[0]
        result.append(sum(comb(n, k)*(u-1)**(n-k)*page(0, 3, k, 0, 0, 0, 0)
                          for k in range(n+1)))
    return result


def main():
    deck = read_banks()
    fees = source("LateDirectSixFees").split("def ticks")[1]
    ticks = [list(map(int, row.split(","))) for row in re.findall(r"\| [012] => \[([^\]]+)\]", fees)]
    w = replay.E.weights(tuple((k, n) for k in range(3) for n in range(7, 29)))
    counts = Counter()
    rows = []
    with patch.object(I.V.T, "level", read_level()), patch.object(I, "prices", common.prices), \
            patch.object(common, "mass", bound):
        for n in range(28, 6, -1):
            local = Counter()
            values = solve(n, deck, local)
            counts.update(local)
            margins = []
            for k, u in enumerate((16, 32, 64)):
                den = u**n * 4096**n * 4 * replay.R.T.WORD**(n+1) * 2**72 * 2048**n
                margins.append(ticks[k][n-1] - ceil(w[u, n]*values[k]/den))
            rows.append(margins)
            print(n, margins, sum(local.values()), local[0, 1], max(local)[0], flush=True)
    print("minima", list(map(min, zip(*rows))), "sum", sum(map(sum, rows)))
    print("states", sum(counts.values()), "ones", counts[0, 1], "max shift", max(counts)[0],
          "distinct", len(counts))


if __name__ == "__main__":
    main()
