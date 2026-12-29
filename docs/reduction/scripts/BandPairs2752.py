"""Round the 20-bit affine output once per width and load, using Lean's weights."""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
from Uniform2752InteriorBandTicks import load
from Uniform2752InteriorFrozen import caps


def verified_parts(work):
    manifest = HERE / "Uniform2754WorkerThreeInteriorCheap.sha256"
    hashes = {name: digest for digest, name in
              (line.split() for line in manifest.read_text().splitlines())}
    assert len(hashes) == 12
    data = {}
    for shard in range(4):
        name = f"affine/part{shard}"
        raw = (work / name).read_bytes()
        assert sha256(raw).hexdigest() == hashes[name]
        for line in raw.splitlines():
            i, e, y, t = map(int, line.split())
            assert i % 4 == shard and (i, e) not in data and y >= 0 and t >= 0
            data[i, e] = y, t
    assert len(data) == 9704
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path, help="parent of affine/part0 through part3")
    parser.add_argument("--rows", action="store_true", help="print k q numerator pairTicks oldTicks")
    args = parser.parse_args()
    data = verified_parts(args.work)
    plan = load(SRC / "Uniform2752InteriorBandPlan.lean")
    assert len(plan) == 3825
    old_text = (SRC / "Uniform2752InteriorBandTicks.lean").read_text()
    old = {(int(k), int(q)): int(t, 16) for k, q, t in re.findall(
        r"\| (\d), (\d+) => (0x[0-9a-f]+)", old_text.split("def tickSum :")[1])}
    weights = {}
    for q in range(4, 29):
        text = (SRC / f"Uniform2752InteriorBandTicks_q{q}.lean").read_text()
        for k in range(3):
            pattern = rf"theorem weight_{k}_{q} : W {k} {q} = \((0x\w+) : ℚ\) / (0x\w+)"
            a, b = re.findall(pattern, text)[0]
            weights[k, q] = int(a, 16), int(b, 16) * (16 << k)**q * 2**200
    assert weights.keys() == old.keys() and len(old) == 75

    sums = Counter()
    groups = set()
    separate = 0
    for i, ((u, q, j, tr), digit) in enumerate(plan):
        k = (16, 32, 64).index(u)
        key = k, q, j, tr
        assert key not in groups and (5-k if tr else 1) <= j < 28
        groups.add(key)
        a, den = weights[k, q]
        prev = 0
        for e in caps(q, digit):
            assert prev < e <= q
            y, t = data.pop((i, e))
            assert (a*y + den-1)//den == t
            sums[k, q] += y
            separate += t
            prev = e
        assert prev == q
    assert not data and sums.keys() == old.keys() and separate == 2220773147

    total = 0
    margins = []
    for (k, q), y in sorted(sums.items()):
        a, den = weights[k, q]
        assert a >= 0 and den > 0
        t = (a*y + den-1)//den
        assert (t-1)*den < a*y <= t*den and t <= old[k, q]
        margins.append((old[k, q]-t, 16 << k, q))
        total += t
        if args.rows:
            print(k, q, y, t, old[k, q])

    spill = (SRC / "Uniform2752InteriorFoldSpill.lean").read_text()
    body = spill.split("def spillTab : List (List ℕ) :=")[1].split("/--")[0]
    cells = list(map(int, re.findall(r"\d+", body)))
    assert len(cells) == 75 and sum(cells) == 3752528
    assert sum(old.values()) + sum(cells) == 2530580843
    assert total == 2220768243 and total + sum(cells) == 2224520771
    assert min(margins) == (31, 32, 4)
    print("75 pairs, sum", total, "including spill", total+sum(cells))
    print("saved ticks", separate-total, "least margin (ticks, width, load)", min(margins))


if __name__ == "__main__":
    main()
