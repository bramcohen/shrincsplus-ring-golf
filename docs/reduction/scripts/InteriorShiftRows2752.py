"""Check the flattened prefix matrices for all selected Interior groups."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorBandTicks as ticks

F = ticks.F


def flatten(f, row, mark):
    out = defaultdict(int)
    l, r = 2*f % 8, (2*f+1) % 8
    for h, a, b, t, x, y, z in row:
        assert min(a, b, t, x, y, z) >= 0
        out[l, h, mark] += a
        out[r, h, mark] += b+t
        out[l, h, 0] += x
        out[r, h, 0] += y+z
    return {k:v for k, v in out.items() if v}


def check():
    groups = defaultdict(list)
    for (u, q, j, branch), digit in ticks.load(ROOT/'src/Uniform2752InteriorBandPlan.lean'):
        prev = 0
        for e in ticks.frozen.caps(q, digit):
            groups[u, q, e, prev].append((j, bool(branch)))
            prev = e
    blocks = rows = nnz = comparisons = checked = 0
    digest = sha256()
    for key, cases in groups.items():
        u, q, e, prev = key
        j, triple = max(cases)
        if j < 4:
            continue
        prices = F.P.rates(u, q, e, j, triple, cover_price=F.price)
        for b in range(j//4):
            blocks += 1
            book = min(b, 2)
            i = 4*b
            hi = F.J.cap(u, b, e)
            lo = F.J.cap(u, b, prev) if prev else 0
            flags = range(1 << min(b, 3))
            table = {}
            for f in flags:
                sites = prices.arrivals[f >> 1][i:i+4]
                slots = tuple(x[f] for x in prices.slots[i:i+4])
                op = F.matrix(book, sites, hi, lo, slots, 4, False)
                assert len(op) == F.CENTERS[b]+int(b > 0)
                for c, row in enumerate(op):
                    for m in (0, 1):
                        d = flatten(f, row, m)
                        rows += 1
                        nnz += len(d)
                        table[f, c, m] = d
                        digest.update(repr((key, b, f, c, m, sorted(d.items()))).encode()+b'\n')
            for (f, c, m), d in table.items():
                for g in flags:
                    if f & g != f:
                        continue
                    comparisons += 1
                    other = table[g, c, m]
                    mask = ((2*f) ^ (2*g)) % 8
                    for (t, h, z), a in d.items():
                        assert 0 <= h <= F.CENTERS[b+1]
                        assert t == (2*f+t%2) % 8
                        w = t ^ mask
                        assert w == (2*g+t%2) % 8 and w & t == t
                        assert w < 1 << min(b+1, 3)
                        assert a <= other.get((w, h, z), 0)
                        checked += 1
    assert len(groups) == 631 and blocks == 2472
    print(len(groups), blocks, rows, nnz, comparisons, checked)
    print(digest.hexdigest())


if __name__ == '__main__':
    check()
