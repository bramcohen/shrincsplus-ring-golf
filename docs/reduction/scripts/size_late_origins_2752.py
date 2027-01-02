"""Price common geometric opening bounds on the modeled late pages."""
from fractions import Fraction as Q
from math import comb, ceil
from pathlib import Path
import re
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_late_exact_2752 import I, S, bound, common, read_banks, read_level, replay, source


def openings():
    deck = read_banks()
    pages = {}
    with patch.object(I.V.T, "level", read_level()), patch.object(I, "prices", common.prices), \
            patch.object(common, "mass", bound):
        for n in range(28, 6, -1):
            suffix = None
            for b in range(10, 1, -1):
                suffix = S.advance(n, 16, b, deck, suffix)
            for u in (16, 32, 64):
                page = S.advance(n, u, 1, deck, suffix)
                root = S.advance(n, u, 0, deck, page)[0]
                pages[u, n] = [root(0, 3, k, 0, 0, 0, 0) for k in range(n+1)]
    return pages


def prices(raw):
    fees = source("LateDirectSixFees").split("def ticks")[1]
    ticks = [list(map(int, row.split(","))) for row in re.findall(r"\| [012] => \[([^\]]+)\]", fees)]
    ws = replay.E.weights(tuple((k, n) for k in range(3) for n in range(7, 29)))

    def weight(u, n):
        return ws[u, n] / (u**n * 4096**n * 4 * replay.R.T.WORD**(n+1) * 2**72 * 2048**n)

    # Check the opening-only rounding experiment from the note too.
    for bits, expected in ((5, (7, 40598660)), (6, (0, 46775416))):
        def rounded(x):
            shift = max(0, (x-1).bit_length()-bits)
            return (((x-1) >> shift) + 1) << shift
        changes = []
        for j, u in enumerate((16, 32, 64)):
            for n in range(7, 29):
                amount = sum(comb(n, k)*(u-1)**(n-k)*rounded(x)
                             for k, x in enumerate(raw[u, n]))
                changes.append(ticks[j][n-1] - ceil(weight(u, n)*amount))
        assert (sum(x < 0 for x in changes), sum(changes)) == expected

    for j, u in enumerate((16, 32, 64)):
        margins = []
        for n in range(7, 29):
            total = sum(comb(n, k)*(u-1)**(n-k)*x for k, x in enumerate(raw[u, n]))
            margins.append(ticks[j][n-1] - ceil(weight(u, n)*total))
        print("width", u, "min margin", min(margins), "at", margins.index(min(margins))+7,
              "sum", sum(margins))
        terms = [comb(28, k) * (u-1)**(28-k) * x for k, x in enumerate(raw[u, 28])]
        total = sum(terms)
        charge = sum(Q(comb(11, k), comb(28, k)) * terms[k] for k in range(12))
        scaled = charge / (2**38 * (u-1))**17
        print("width", u, "low ppm", sum(terms[:7])*10**6//total,
              "11 via 28", ceil(weight(u, 11)*scaled), "11 direct",
              ceil(weight(u, 11)*sum(comb(11, k)*(u-1)**(11-k)*x
                                     for k, x in enumerate(raw[u, 11]))),
              "max ticks", max(ticks[j][6:]))
    price = {}
    room = 1326 * 2**20 - 1197539527
    for slope in [Q(1), Q(3, 2), Q(8, 5), Q(5, 3), Q(7, 4), Q(2), Q(9, 4), Q(5, 2)]:
        for i in range(7, 29):
            env = [[0]*29 for _ in range(3)]
            mult = [[0]*29 for _ in range(3)]
            for n in range(i, 29):
                scale = 2**(38*n-151)*slope**(n-i)
                amount = 0
                for j, u in enumerate((16, 32, 64)):
                    unit = weight(u, n)*scale
                    for k, x in enumerate(raw[u, n]):
                        env[j][k] = max(env[j][k], x/scale)
                        mult[j][k] += unit*comb(n, k)*(u-1)**(n-k)
                    amount += sum(a*b for a, b in zip(env[j], mult[j]))
                val = ceil(amount) - sum(sum(t[i-1:n]) for t in ticks)
                price[i, n] = min(price.get((i, n), (val, slope)), (val, slope))
        if slope not in (1, Q(3, 2), Q(5, 3), Q(5, 2)):
            continue
        best = {6: {0: (0, ())}}
        for n in range(7, 29):
            best[n] = {}
            for i in range(7, n+1):
                val, selected = price[i, n]
                for count, (prev, path) in best[i-1].items():
                    offer = prev+val, path+((n, str(selected)),)
                    best[n][count+1] = min(offer, best[n].get(count+1, offer))
        b = min(k for k, (cost, _) in best[28].items() if cost <= room)
        print("through", slope, "blocks", b, best[28][b], "previous",
              best[28][b-1][0] if b > 1 else None, "single", best[28][1][0])


if __name__ == "__main__":
    prices(openings())
