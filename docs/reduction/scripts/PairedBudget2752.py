"""Price the two replay cuts on the S graph and compare fixed bill allocations."""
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


for label, cut in [
    ('M1 only', lambda n, d: n == 'Uniform2752M1' and d == 'Uniform2754PairedLowComplete'),
    ('Heavy only', lambda n, d: n == 'Uniform2752HeavyBillParts' and high(n, d)),
    ('Low', low),
    ('High', high),
    ('Both', lambda n, d: low(n, d) or high(n, d)),
]:
    gone = size.keys() - reach(cut)
    total = sum((size[n] for n in gone))
    print(label, len(gone), total, 27555974 - total)
    assert (len(gone), total) == {'Low': (281, 1506756), 'High': (321, 331112), 'Both': (602, 1837868)}.get(label, (0, 0))
s = F(5713, 4002)
f = F(197, 151)
lo = F(2786815191, 10 ** 6) * f
hi = 109 * f
for j in [F(47115, 10), 2280 + F(2530580843, 2 ** 20), 2280 + F(4271, 2)]:
    gap = 10375 - lo - s * (j + F(9322, 1000))
    print('low', j, gap, float(gap), float((lo + gap) / f))
    assert gap > 0

for label, ticks in [
    ('original', 5284316 + 390492639 + 9286386 + 114961936),
    ('split287', 5335126 + 388974387 + 9278169 + 3 + 236771465),
    ('H221', 5801368 + 388974387 + 9278169 + 3 + 1547711 + 236771465 + 1320238),
]:
    raw = F(71358, 100) - F(ticks, 2 ** 20)
    gap = s * raw - hi
    assert gap > 0
    print('high', label, ticks, raw, float(raw), gap, float(gap), float((hi + gap) / f))
