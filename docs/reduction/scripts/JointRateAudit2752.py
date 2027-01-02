"""All rates, keeping the actual small-menu choice and the frozen grid distinct."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import Uniform2752InteriorGrid as G

total = Counter()
for q in range(4,29):
    grid = G.table(q,False,False)
    lo = 0
    stats = Counter()
    for hi in G.endpoints(q,False):
        end = G.original(q,hi)
        rows = []
        for r in range(lo,hi+1):
            original = G.original(q,r)
            rows.append(original)
            stats['rates'] += 1
            for first in range(3):
                for z,(x,y,t) in enumerate(zip(original[first],end[first],grid[r][first],strict=True)):
                    assert x <= t
                    stats['cells'] += 1
                    stats['strict' if x<t else ('tight' if x else 'zero')] += 1
                    if x>y:
                        if not stats['violations']:
                            print('endpoint alone',q,lo,hi,r,first,z,x,y)
                        stats['violations'] += 1
        assert G.maximum(rows)==grid[hi]
        stats['intervals'] += 1
        lo = hi+1
    total.update(stats)
    print(q,dict(stats))
print('sum',dict(total))
