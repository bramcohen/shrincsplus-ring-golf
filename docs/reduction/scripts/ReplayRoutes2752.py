"""Price three import cuts and verify the centered contraction coefficients."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import sys

root = Path(sys.argv[1])

def read(name, d):
    b = (root / name).read_bytes()
    assert hashlib.sha256(b).hexdigest() == d
    return b.decode().splitlines()
g = {n: ds for n, *ds in map(str.split, read('graph.tsv', 'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc'))}
size = {n: int(z) for n, z, _ in map(str.split, read('sizes.tsv', '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')[1:])}

def reach(skip):
    todo = ['SecurityBands2752', 'SecurityClose2752']
    seen = set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        todo.extend((d for d in g[n] if not skip(n, d)))
    return seen
assert reach(lambda n, d: False) == set(size)

def low(n, d):
    return d.startswith('Uniform2754PairedLowWidthRun') and (not n.startswith('Uniform2754PairedLowWidthRun'))

def high(n, d):
    return d == 'Uniform2754PairedHighDuoSchedulePacked2752'


def fusion(n, d):
    return d == 'ShrinkTrimComplete2752'


def profile(n, d):
    return d.startswith('Uniform2754PairedLowProfile') and not n.startswith('Uniform2754PairedLowProfile')


def all_three(n, d):
    return low(n, d) or high(n, d) or fusion(n, d)


ratio = F(341, 467) * F(4411, 4670)
gap = 27555974
lost = {}
for cut in (profile, low, high, fusion, all_three):
    gone = size.keys() - reach(cut)
    lost[cut] = gone
    raw = sum(size[n] for n in gone)
    print(cut.__name__, len(gone), raw, gap - raw, round(raw * ratio), gap - round(raw * ratio))
assert lost[profile] < lost[low]
assert lost[all_three] == lost[low] | lost[high] | lost[fusion]
assert sum(len(lost[k]) for k in (low, high, fusion)) == len(lost[all_three]) == 1437
assert sum(size[n] for n in lost[all_three]) == 7768696
assert [(n, d) for n in g for d in g[n] if fusion(n, d)] == [
    ('Uniform2754ChainRimAccepted', 'ShrinkTrimComplete2752')]
for n in ('Uniform2754RimArithmeticFusionEarly34DataClosed2752',
          'Uniform2754RimArithmeticEndIntervalFresh28'):
    assert n in lost[fusion]
reserve = 409411 + 218553 + 909000 + 222847 + 238158
for k in (fusion, all_three):
    net = sum(size[n] for n in lost[k]) - reserve
    print('reserve', k.__name__, net, round(net * ratio), gap - round(net * ratio))

for k in (500, 501, 502, 503, 511, 512, 513, 523, 900):
    assert f'Uniform2754RimArithmeticScaleAdaptiveCompact{k}' in lost[fusion]
reserve += 468165 + 576000 + 222582
assert reserve == 3264716
for k in (fusion, all_three):
    net = sum(size[n] for n in lost[k]) - reserve
    print('eight rows', k.__name__, net, round(net * ratio), gap - round(net * ratio))

for key in (['Rank'+str(i) for i in range(4)]+['Bank'+str(i) for i in range(4,8)]+
            ['Packed'+str(i) for i in range(6)]+['Book','StripeBook']):
    assert 'Uniform2754RimArithmeticReduced'+key in lost[fusion]
reserve += 219452
for k in (fusion, all_three):
    net = sum(size[n] for n in lost[k]) - reserve
    print('nine rows', k.__name__, net, round(net * ratio), gap - round(net * ratio))

from math import comb
# Compare coefficients of X^a Y^b in two consecutive binomial translations.
for h in range(29):
    for f in range(h + 1):
        for j in range(h - f + 1):
            for a in range(h - f - j + 1):
                r = f + j + a
                assert (comb(h, r) * comb(r, f) * comb(r-f, j)
                        == comb(h, f) * comb(h-f, j) * comb(h-f-j, a))
assert sum(29-c for c in range(6)) == 159
for delta in (F(2671387045-2786815191, 10**6), F(84325769, 10**6)-109):
    print('conditional change', delta * F(197, 151))
