"""Check the 160-endpoint nontriple comparison against the selected band ticks."""
import re
import sys
from bisect import bisect_left
from fractions import Fraction
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorGrid as grid
import Uniform2754WorkerThreeEarlyPrices as P

UNIT = 10**6
HIGH = (1, 2, 3, 4, 5, 6, 7, 9, 11, 16)
OFFSETS = (
    (), (), (), (), (8,), (7, 9), (7,), (5, 7, 10),
    (5, 7, 9), (5, 7, 9), (3, 5, 7, 10), (3, 4, 5, 7, 10),
    (3, 4, 5, 6, 7, 9, 12), (2, 3, 4, 5, 6, 8, 12),
    (2, 3, 4, 5, 6, 7, 9, 12), (1, 2, 3, 4, 5, 6, 8, 12),
    (1, 2, 3, 4, 5, 6, 7, 9, 12), (1, 2, 3, 4, 5, 6, 8, 11),
    HIGH, (1, 2, 3, 4, 5, 6, 7, 9, 12), HIGH, HIGH,
    HIGH[1:], HIGH[1:], HIGH[1:],
)


def front_bound(u, q, j, e):
    base = P.basic(u, q)

    def donor(t):
        if t < 0:
            return P.ZERO
        assert t < j
        count = bool(base[t]) + bool(base[t + 1])
        pair = (P.ALPHA // 2,) * 2 if count == 2 else (0, P.ALPHA if count else 0)
        return pair + P.ZERO[2:]

    top = 0
    for s in range(j + 1, j + 10):
        if not base[s]:
            continue
        rows = (P.ZERO,) + tuple(donor(s - h) for h in range(10, 20))
        v = base[s] + (e if s >= 11 else 0)
        if 11 <= s <= 14:
            v += P.F.initial_extra(u)
        top = max(top, ceil(v + Fraction(P.transport(False, rows), P.ALPHA)))
    return top


def factors(q, ends):
    reference = grid.table(q, False, False)
    prices = [grid.original(q, r) for r in ends]
    out = []
    factor = [UNIT] * 3
    for r, row in enumerate(reference):
        new = prices[bisect_left(ends, r)]
        for f in range(3):
            assert len(new[f]) == len(row[f]) == 7
            for z, w in zip(new[f], row[f], strict=True):
                if z > w:
                    assert w > 0
                    factor[f] = max(factor[f], (UNIT * z + w - 1) // w)
                assert UNIT * z <= factor[f] * w
        out.append(tuple(factor))
    return out


def main():
    assert len(OFFSETS) == 25
    count = total = extra = size = 0
    for q, offsets in enumerate(OFFSETS, 4):
        ends = tuple(q + d for d in offsets) + (2 * q + 4,)
        assert sorted(set(ends)) == list(ends)
        size += len(ends)
        ratios = factors(q, ends)
        path = ROOT / f"src/Uniform2752InteriorBandTicks_q{q}.lean"
        blocks = path.read_text().split("@[irreducible] def bands_")[1:]
        assert len(blocks) == 3
        for k, block in enumerate(blocks):
            assert block.startswith(f"{k}_{q} ")
            u = 16 << k
            start = next(s for s, x in enumerate(P.basic(u, q)) if x)
            for line in block.splitlines():
                if not line.startswith(("  (true,", "  (false,")):
                    continue
                e, j, _, ticks = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
                count += 1
                total += ticks
                if line.startswith("  (false,"):
                    first = min(2, max(0, start - j - 1))
                    r = front_bound(u, q, j, e)
                    assert 0 <= r <= ends[-1]
                    extra += (ratios[r][first] - UNIT) * ticks
    assert size == 160 and count == 9704 and total == 2526828315
    combined = (total + 3752528) * UNIT + extra
    assert 10 * combined <= 25033 * 2**20 * UNIT
    print(size, "endpoints,", count, "bands,", extra, "additional millionths of a tick")
    print("total ticks rounded up", (combined + UNIT - 1) // UNIT)


if __name__ == "__main__":
    main()
