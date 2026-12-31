"""Check the closed set of predecessor triples for every requested cache group."""
from itertools import groupby
from pathlib import Path
import re
import runpy

model = runpy.run_path(str(Path(__file__).with_name('CacheWeights2752.py')))
src = model['read']('CachedRows')
rows = []
for flag, fields in re.findall(r'\.entry ⟨(true|false),([0-9,]+)⟩', src):
    b, s, m, k, a, c = map(int, fields.split(','))
    rows.append((275*(flag == 'true')+25*b+5*s+m, 49*k+7*a+c))
assert len(rows) == 978 and rows == sorted(set(rows))
extra = queries = transitions = 0
shapes = set()
for p, batch in groupby(rows, lambda pair: pair[0]):
    s, m = p//5 % 5, p % 5
    retain = p < 275 and m != 0
    powers = [49*k+7*a+c for k in range(7) for a in range(7-k) for c in range(7-k-a)
              if (a > 0 and k == 0 if m == 4 else k > 0)
              and (s < 2 or a == 0) and (s < 4 or c == 0)]
    output = [u for u in powers if retain or u % 49 != 0]
    assert output == [v for _, v in batch]
    shapes.add(tuple(output))
    for u in powers:
        parent = u - (1 if u % 7 else 7 if u % 49 else 49)
        assert parent == 0 or parent in powers[:powers.index(u)]
    n = len(model['table'](p >= 275, p//25 % 11)[2])
    extra += len(powers)-len(output)
    queries += n*len(output)
    transitions += n*len(powers)
print(len(shapes), extra, queries, transitions)
