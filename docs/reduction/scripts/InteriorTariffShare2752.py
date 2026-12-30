"""Check the frozen tariff partition at each load and coverage."""
from ast import literal_eval
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from InteriorSlotCost2752 import F


def degrees(q, c):
    assert 192 < c <= 256
    return tuple(F.X.choose(q, c-128*a-64*b, 128 if a else (64 if b else 0), 4-a-b)
                 for a in range(2) for b in range(4-2*a))


def partition():
    groups = defaultdict(list)
    for q in range(4, 29):
        for c in sorted(set(F.P.P.F.coverage(q)[:36])):
            groups[c, degrees(q, c)].append(q)
    assert sum(map(len, groups.values())) == 204
    return groups


def main():
    groups = partition()
    assert len(groups) == 48
    lean = Path(__file__).resolve().parents[3] / 'src' / 'Uniform2752InteriorBandTariffRep.lean'
    literal = lean.read_text().split('def shares : List Entry := ')[1].split(']')[0]+']'
    expected = [((q,c), qs[0]) for (c,_),qs in sorted(groups.items()) for q in qs[1:]]
    assert literal_eval(literal) == expected and len(expected) == 156
    seen = set()
    by_coverage = defaultdict(list)
    for (c, ds), qs in sorted(groups.items()):
        by_coverage[c].append((ds, qs))
        representative = F.tariff(qs[0], c)
        assert all(F.tariff(q, c) == representative for q in qs)
        seen.add(representative)
    assert len(seen) == 48
    assert len(by_coverage) == 45
    assert [c for c, rows in by_coverage.items() if len(rows) > 1] == [214,220,221]
    print('204 pairs, 48 tariffs, 45 coverages')
    for c, rows in by_coverage.items():
        if len(rows) > 1:
            print(c, rows)


if __name__ == '__main__':
    main()
