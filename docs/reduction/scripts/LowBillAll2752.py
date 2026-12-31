"""Retained comparison arithmetic over all 28 guarded rows."""
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import DirectGroupedLimits2752 as direct
import Uniform2754WorkerThreeWalkBill2752 as bill
from Uniform2754WorkerThreeSixPrefix import settings


def main(grouped):
    assert __debug__
    direct.main(grouped, 28)
    entries = grouped.read_text().splitlines()
    source = (SRC / "RetainSourceDefs2752.lean").read_text()
    prices = (SRC / "RetainRefinedCaps2752.lean").read_text().split("def widthTicks")[0]
    triples = re.findall(r"\((\d+), (\d+), (\d+)\)", prices)
    assert len(triples) == 23 and bill.WIDTHS == (16, 32, 64)
    digest = sha256()
    replay = sha256()
    counts = [0, 0]
    for t in range(28):
        q = t + 1
        row = [t]
        if q >= 3:
            load, cap, numerator = entries[q-3].split()
            assert int(load) == q
            limit = (int(cap) << 512) // 10**6
            z = int(numerator, 16)
            assert 0 <= z <= limit
            counts[0] += 1
            row.extend((z, limit))
        if q >= 6:
            cuts = [settings(u, q) for u in bill.WIDTHS]
            if q >= 20:
                line = source.split(f"def cuts{q} :", 1)[1].splitlines()[0]
                assert cuts == [tuple(map(int,p)) for p in re.findall(r"\((\d+),(\d+)\)", line)]
            pairs = bill.UPPER[q]
            assert len(pairs) == 3
            replay.update((" ".join(map(str, [q] + [x for p in pairs for x in p]))+"\n").encode())
            limits, bounds = [], []
            for i, u in enumerate(bill.WIDTHS):
                cap = int(triples[q-6][i])
                w = bill.weight(u, q)
                assert w > 0
                den = bill.D * bill.deck(u, 1, q)
                limit = cap * den * w.denominator // (10**9 * w.numerator)
                m, e = pairs[i]
                assert e >= 0 and 0 < (m << e) <= limit
                limits.append(limit)
                bounds.append(m << e)
                counts[1] += 1
                row.extend((*cuts[i], m << e, limit))
            r = sum(limits) + 1
            a, b, c = bounds
            p = a + r * (b + r * (a+b+c))
            assert p < r**3 and p % r <= limits[0] and p // r % r <= limits[1]
            assert p // r // r - p % r - p // r % r == c <= limits[2]
        digest.update((" ".join(map(str, row))+"\n").encode())
    assert counts == [26, 69]
    print("counts", *counts)
    print("rows", digest.hexdigest())
    print("walk", replay.hexdigest())


if __name__ == "__main__":
    main(Path(sys.argv[1]))
