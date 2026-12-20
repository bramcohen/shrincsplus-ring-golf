"""Enumerate the served Paid domain and dense certificate dimensions.

This counts requirements, not the validity or nonzero support of prices.
No private data files are needed.
"""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "generators"))
from deep_shapes import gap


def terminal_work(c):
    # Count a proposed finite replay. Each summand has two word factors
    # and a previous entry. Support pruning must be justified separately.
    for guarded, copies in ((True, 60), (False, 36)):
        stage = "guard" if guarded else "paid"
        for k in range(29 if guarded else 1):
            for h in range(29-k):
                c[stage+" states"] += copies*(h+1)
                for n in range(29-k):
                    base = copies*16*(n+k+1)
                    c[stage+" dense visits"] += base*(h+1)*sum(i*i for i in range(1,h+2))
                    for h1 in range(h-n+1):
                        h2 = h-n-h1
                        if guarded and h2 > 4:
                            continue
                        c[stage+" degree products"] += base*(n+1)*(h1+1)*(h2+1)
                        c[stage+" packed products"] += base
    c["pay products"] = 24*sum((k+1)*(h-k+1) for h in range(29) for k in range(h+1))


def main():
    src = ROOT / "src"
    text = "".join((src / f).read_text() for f in
                   ("Uniform2754OrdinaryGapLimits.lean", "Alias29WaveGaps.lean"))
    digits = {int(q): int(x) for q, x in re.findall(r"def gaps(\d+) : ℕ := (\d+)", text)}
    loads = range(4, 29)
    for q in loads:
        for t in range(12, 46):
            assert gap(q, t) == digits[q] >> (11*(45-t)) & 2047, (q, t)
    c = Counter()
    marker = set()
    primary = set()
    tilt = set()
    pairs = set()
    for q in loads:
        for t in range(2, 29):
            c["rows"] += 3
            c["moments"] += 3*(q+1)
            cuts = [b for b in (28, 32, 36, 40, 44) if t+14 <= b and (b != 40 or t <= 23)]
            for b in cuts:
                pairs.add((b, max(0, t+22-b)))
                c[f"cut {b}"] += 1
                c["suffix chords"] += sum(r not in (2, 4, 8) for r in range(2, q+1))
            c["cut rates incl singleton"] += len(cuts)*(q+1)
            c["paths"] += 1
            for length in range(1, gap(q, t+11)+1):
                c["lengths"] += 3
                j = min(35-t, 10-(length-1).bit_length())
                end = t+11+j
                g = gap(q, end) if end < 46 else 0
                c["area factors"] += 1
                for m in (max(0, 11-lg-t) for lg in (4, 5, 6)):
                    tilt.add((m, length))
                    if length <= 8:
                        primary.update((m, length, k) for k in range(2, q+1))
                if length > 8:
                    c["area only"] += 3
                    continue
                c["short"] += 3
                c["explicit bills"] += 3*(q-1)
                c["marker uses"] += j
                c["marker dots"] += j*(q-1)
                c["marker products"] += j*(q-1)*(q+1)
                for h in range(1, j+1):
                    marker.add((length, h, g >> (j-h)))
    menu = (2,3,4,5,6,7,8,10,12,16,22,28)
    other = (2,3,4,5,6,8,10,14,22,28)
    edge = {(m,l,min(b for b in (menu if m <= 1 else (3,6,10,28)) if b >= k))
            for m,l,k in primary}
    alias = {(m,l,min(b for b in (menu if m == 0 else other) if b >= k))
             for m,l,k in primary if m <= 2 and l <= 4}
    c.update({"marker keys": len(marker), "marker dense": len(marker)*4*29**2,
              "tilt keys": len(tilt), "tilt cells": len(tilt)*4*4,
              "edge keys": len(edge), "edge cells": len(edge)*12,
              "alias keys": len(alias), "alias cells (two components)": len(alias)*2*2,
              "degree cells": len(alias)*29, "cut-offset pairs": len(pairs)})
    terminal_work(c)
    for name, count in sorted(c.items()):
        print(f"{name:32} {count:10,}")


if __name__ == "__main__":
    main()
