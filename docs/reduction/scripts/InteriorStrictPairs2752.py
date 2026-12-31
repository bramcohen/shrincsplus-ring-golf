"""Replay selected interior pairs with unpacked entries and strict growth."""
from collections import Counter
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeInteriorCheap as C

T, F = C.T, C.F


def run():
    plan = T.load(HERE.parents[2] / "src" / "Uniform2752InteriorBandPlan.lean")
    F.terminal = lambda g: C.terminal(g, False)
    for q in range(4, 29):
        if len(sys.argv) > 1 and q not in map(int, sys.argv[1:]):
            continue
        for u in (16, 32, 64):
            n = total = 0
            for (width, load, j, branch), digit in plan:
                if (width, load) != (u, q):
                    continue
                prev = 0
                for e in T.frozen.caps(q, digit):
                    p = F.P.rates(u, q, e, j, bool(branch), cover_price=F.price)
                    total += F.value(u, q, j, bool(branch), e, prev, p, blend=C.blend)
                    n += 1
                    prev = e
            weight = F.J.weights()[u, q]
            ticks = ceil(weight * total / (u**q * 2**200))
            print(q, u, n, total, ticks, flush=True)


def check(path):
    text = (HERE.parent / "InteriorJointClosure2752.md").read_text()
    limits = {}
    for line in text.split("The exact 75-entry integer table", 1)[1].split("| **Column sums**")[0].splitlines():
        if line.startswith("| ") and line[2].isdigit():
            row = list(map(int, line.replace(",", "").strip("|").split("|")))
            assert len(row) == 7
            for k in range(3):
                limits[row[0], 16 << k] = row[1+2*k]
    assert len(limits) == 75 and sum(limits.values()) == 2220768243
    counts = Counter()
    for (u, q, j, branch), digit in T.load(HERE.parents[2] / "src" / "Uniform2752InteriorBandPlan.lean"):
        counts[q, u] += len(T.frozen.caps(q, digit))
    sums = Counter()
    for line in path.read_text().splitlines():
        q, u, n, total, ticks = map(int, line.split())
        assert n == counts.pop((q, u)) and total >= 0
        weight = F.J.weights()[u, q]
        x = weight.numerator * total
        y = weight.denominator * u**q * 2**200
        assert (ticks-1)*y < x <= ticks*y <= limits[q, u]*y
        sums[u] += ticks
    print("partial" if counts else "complete", sorted(sums.items()), sum(sums.values()))
    assert not counts
    assert 257 * sum(sums.values()) <= 572283269120


if __name__ == "__main__":
    if sys.argv[1:2] == ["--check"]:
        check(Path(sys.argv[2]))
    else:
        run()
