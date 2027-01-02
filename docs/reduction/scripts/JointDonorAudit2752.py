"""Compare every exact subset numerator to the packed grouped tariff."""
from collections import Counter
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import Uniform2754WorkerThreeInteriorFold as F


def unpack(col):
    count, shift, pairs = col
    assert count and all(0 <= v < 1 << (count*shift) for key,v in pairs)
    for i in range(count):
        row = {key:(v >> (i*shift)) % (1<<shift) for key,v in pairs}
        assert sum(x * F.UNIT**len(key) for key,x in row.items()) < (1<<shift)
        yield row


def check(q, c):
    terms, row, matrix = F.X.expansion(q,c)
    fees, cols = F.tariff(q,c)
    packed = [list(unpack(col)) for col in cols]
    stats = Counter(tables=1, terms=len(terms), retained=sum(map(len,packed)))
    expected = Counter()
    for i,a in row:
        term = terms[i]
        assert 1 <= len(term) <= 4 and a >= 0
        top = tuple(k for k in term if k >= 6)
        d = len(term)-len(top)
        if d:
            for k in term:
                if k < 6:
                    expected[top,k,d] += 12*a//d
        else:
            expected[top,0,0] += 12*a
    assert expected == dict(fees)
    for selected,items in matrix:
        degree = len(selected)
        assert 1 <= degree <= 4
        scale,rem = divmod(F.COMMON**degree,prod(F.SHAPE[k] for k in selected))
        assert not rem
        want = Counter()
        for i,v in items:
            rest = list(terms[i])
            for k in selected:
                rest.remove(k)
            assert v >= 0
            want[tuple(F.GROUPS[k] for k in rest)] += v*scale
        assert any(all(have.get(k,0) >= v for k,v in want.items())
                   for have in packed[degree-1]), (q,c,selected)
        stats[degree] += 1
    return stats


total = Counter()
for q in range(4,29):
    one = Counter()
    for c in sorted(set(F.X.F.coverage(q))):
        one.update(check(q,c))
    total.update(one)
    print(q,dict(one))
print("total",dict(total))
