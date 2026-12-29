"""Check the short cover classes at the grouped endpoints, cut 26."""
from collections import Counter
from functools import cache
from math import ceil, factorial
from fractions import Fraction
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGuard as guard


def counts(h, d):
    """Exact final generation counts with the cap in HighSource.templates."""
    end = 1 << h

    @cache
    def walk(left, right, remaining):
        result = Counter()
        for i in range(min(h, d-1)):
            step = 1 << (h-i-1)
            x = (right+step)//(2*step)
            lo, hi = max(0, (2*x-1)*step), min(end, (2*x+1)*step)
            if left < lo <= right < hi:
                if remaining == 1:
                    result[i] += int(hi == end)
                else:
                    result.update(walk(right, hi, remaining-1))
        return result

    row = walk(-1, 0, d)
    return tuple(row[i] for i in range(max(+row, default=-1)+1))


def geometry():
    full = [(1, 2), (3, 2, 3), (8, 8, 6, 5), (27, 20, 17, 12, 8)]
    short = {(3, 5): (0, 2, 3), (4, 6): (5, 4, 8, 7)}
    zeros = 0
    for j in range(36, 44):
        h = 45-j
        stop = 40 if j < 40 else 44
        den = 1 << (stop-1-j)
        old = guard.templates(j, stop)
        for d in range(3, 7):
            row = counts(h, d)
            assert row == (full[d-3] if h >= d-1 else short.get((h,d), ()))
            assert (not row) == (d > 1+(1 << (h-1)))
            zeros += 32*(not row)
            first = den*sum(row)
            if j < 40:
                first = first-row[0] if j < 39 else 0
            second = sum(x << i for i,x in enumerate(row))
            assert old.get(d, (0,0)) == (factorial(d)*first, factorial(d)*second)
    assert zeros == 128
    print("templates agree for 32 pairs, zero cells", zeros)


def guard_totals(path):
    lines = path.read_bytes()
    assert guard.fold.digest(lines) == "01d1bd9ebc3acc7ff0fa1e023c34080f233bbb98dcadc561bb9157a4dd9ee028"
    rows = [tuple(map(int, line.split())) for line in lines.splitlines()]
    assert len(rows) == len({row[:3] for row in rows}) == 256
    costs = [sum(row[i] for row in rows) for i in range(3,7)]
    assert costs == [110458217, 6507536, 452307, 26208]
    assert sum(not row[i] for row in rows for i in range(3,7)) == 128
    print("Guard by size", costs, "total", sum(costs))


def archived(prefix, groups, bill):
    """Price the supplied decimal prefix rows as exact rational inputs."""
    for path, sha in [
        (prefix, "693fb36a47c0066cf07c86d9f606f42383c83fced27c4086e065160a2cad0f06"),
        (groups, "57da3b04dc0b3f131dcaa97013964dd3d732aa0aeb44dac8e1956bbd28c705e7"),
        (bill, "c12a536317de9279f48600ad1b740e92c109fb49e0d0d09d342f7cb3db4905cf"),
    ]:
        assert guard.fold.digest(path.read_bytes()) == sha

    with groups.open() as stream:
        weights = {(int(r["width"]), int(r["q"])): Fraction(r["retained_group"])
                   for r in csv.DictReader(stream) if Fraction(r["retained_group"] or "0")}
    assert len(weights) == 32 and min(weights.values()) > 0
    ws = guard.deep.group_weights(guard.deep.main_split())
    assert weights == {(16 << k, n): w/2**20 for (part, k, n), w in ws.items() if part == 1}
    pairs = {(u, q, t, d) for u, q in weights for t in range(37, 45) for d in range(3, 7)}
    scale = 1025*1024
    saved = Counter()
    with bill.open() as stream:
        for u, q, t, d, used in list(csv.reader(stream))[1:]:
            if int(d) <= 6:
                key = tuple(map(int, (u, q, t, d)))
                assert key not in saved
                saved[key] = 1+ceil(scale*Fraction(used))
    assert saved.keys() == pairs and sum(saved.values()) == 3564871

    early = guard.due40()

    @cache
    def rate(first, k, f):
        if first:
            num = early[k][f]
            den = guard.DIRECT_DEN
        else:
            num = guard.terminal(0, k, f)
            den = 1
        return Fraction(num, den*guard.INVOICE_DEN*factorial(f))

    need = {(key, k) for key in pairs for k in range(key[1]+2-key[3])}
    actual = Counter()
    with prefix.open() as stream:
        for line in stream:
            row = line.split()
            t, u, q, k, e, d = map(int, row[:6])
            if d > 6:
                continue
            key = u, q, t, d
            need.remove((key, k))
            assert e == 0 and len(row)-6 == q+2-d-k
            values = list(map(Fraction, row[6:]))
            assert min(values) >= 0
            actual[key] += sum(a*rate(t <= 40, k, f) for f, a in enumerate(values) if a)
    assert not need
    bands = Counter()
    rounded = Counter()
    for (u, q, t, d), price in actual.items():
        shape = sum(x << i for i, x in enumerate(counts(46-t, d)))
        debit = scale*weights[u, q]*shape*price
        bands[d, 40 if t <= 40 else 44] += debit
        rounded[d] += ceil(debit)
    expected = [(2126149, 1228641, 3355173, 3354931),
                (123446, 70631, 194462, 194207),
                (8935, 4560, 13895, 13639),
                (645, 296, 1341, 1085)]
    total = 0
    for d in range(3, 7):
        caps = [ceil(bands[d, s]) for s in (40, 44)]
        target = sum(v for key, v in saved.items() if key[-1] == d)
        print(d, caps, sum(caps), target, target-sum(caps), rounded[d])
        assert (*caps, target, rounded[d]) == expected[d-3]
        assert sum(caps) <= rounded[d] <= target
        total += sum(caps)
    print("total", total, "margin", sum(saved.values())-total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    geometry()
    if len(sys.argv) == 2:
        guard_totals(Path(sys.argv[1]))
    elif len(sys.argv) == 4:
        archived(*map(Path, sys.argv[1:]))
    else:
        assert len(sys.argv) == 1
