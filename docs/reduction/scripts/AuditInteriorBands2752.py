"""Check plan coverage, cutoffs, packing and optional strict replay output."""
from collections import Counter
from math import factorial
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2752InteriorBandTicks as T


def plan_counts():
    path = HERE.parents[2] / "src" / "Uniform2752InteriorBandPlan.lean"
    codes = re.findall(r"\| (\d), (\d+) => \((0x[\da-f]+), (0x[\da-f]+)\)", path.read_text())
    menus = ((), (4,), (2, 6), (1, 3, 7), (1, 2, 4, 8), (1, 2, 3, 6, 12))
    expected = {}
    for kk, qq, plain, triple in codes:
        k, q = int(kk), int(qq)
        for t, code in enumerate((plain, triple)):
            v = int(code, 16)
            for j in range(28):
                v, digit = divmod(v, 6)
                if j < (5-k if t else 1):
                    continue
                caps = set(menus[digit]) & set(range(q)) | {q}
                for e in caps:
                    key = (16 << k, q, j, t, e)
                    assert key not in expected
                    expected[key] = max({0} | {x for x in caps if x < e})
    counts = Counter()
    for (u, q, j, t), digit in T.load(path):
        previous = 0
        for e in T.frozen.caps(q, digit):
            assert expected.pop((u, q, j, t, e)) == previous
            previous = e
            counts[q, u] += 1
    assert not expected and len(counts) == 75 and sum(counts.values()) == 9704
    return counts


def block_checks():
    law = 2**320
    den = 4096 * 360360 * 32**14
    mass = 2**416 * factorial(14)
    assert mass == 3963617280 * den * law
    assert 7*den*law + sum(16*den*2048**m for m in range(5)) < 8*den*law < 2**431
    for k, top in ((7, 18), (4, 12)):
        for c in range(top + 1):
            for r in (0, 1):
                for m in range(15-r):
                    shift = 4*(c+m+r) + 4*max(0, c-k) + 17*m
                    assert mass % (2**shift * factorial(m)) == 0
    for k in range(3):
        u = 16 << k
        for t in (0, 1):
            last = 2 if t else 6
            for j in range(5-k if t else 1, 28):
                pending = set()
                for b in reversed(range(11)):
                    offsets = [s-j for s in range(4*b, 4*b+4) if j < s <= j+last]
                    local = offsets + [d+6 for d in offsets if u*2**(j+d) > 1024]
                    assert len(local) == len(set(local)) and not pending.intersection(local)
                    assert not (b == 0 and any(d > 6 for d in local))
                    pending.update(local)
                    if b == j//4:
                        assert set(range(1, last+1)) <= pending <= set(range(1, 13))
                        pending.clear()
                assert not pending
    for age in range(6):
        assert 2*2**(5-age) + sum(2**(6-i) for i in range(age+1)) == 128


def prices(counts, path):
    text = (HERE.parent / "InteriorJointClosure2752.md").read_text()
    limits = {}
    for line in text.split("The exact 75-entry integer table")[1].split("| **Column sums**")[0].splitlines():
        if line.startswith("| ") and line[2].isdigit():
            row = list(map(int, line.replace(",", "").strip("|").split("|")))
            for k in range(3):
                limits[row[0], 16 << k] = row[1+2*k]
    assert len(limits) == 75 and sum(limits.values()) == 2220768243
    if len(sys.argv) > 2:
        census = Path(sys.argv[2]).read_text()
        labels = re.findall(r"q=(\d+), width (\d+) check exactPair f (\d+) (\d+) ≤ (\d+)", census)
        assert len(labels) == 75
        seen = set()
        for q, u, k, q2, price in labels:
            key = int(q), int(u)
            assert int(u) == 16 << int(k) and q == q2
            assert key not in seen and limits[key] == int(price)
            seen.add(key)
    sums = Counter()
    for line in path.read_text().splitlines():
        q, u, n, y, tick = map(int, line.split())
        assert y >= 0 and counts.pop((q, u)) == n
        w = T.F.J.weights()[u, q]
        den = w.denominator * u**q * 2**200
        assert tick == -(-(w.numerator * y) // den) <= limits[q, u]
        sums[u] += tick
    assert not counts
    total = sum(sums.values())
    assert 257 * total <= 572283269120
    print(sorted(sums.items()), total, 2220768243-total)


if __name__ == "__main__":
    assert __debug__
    counts = plan_counts()
    block_checks()
    print("plan and block checks", len(counts), sum(counts.values()))
    if len(sys.argv) > 1:
        prices(counts, Path(sys.argv[1]))
