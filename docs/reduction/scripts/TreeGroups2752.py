"""Separate the coefficient computation and answer lemmas from execution."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('TreeTerms2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
skip = {'Alias29Tree'+n for n in ('Div','Prf','Coef')}
for x in sorted(before - skip):
    old = g[x] & skip
    if old:
        print(x,role[x],*sorted(old))
        g[x].difference_update(old)
        g[x].update(['Alias29TreePoly','Alias29PkCalls'])
assert reach() == before - skip
for x in sorted(skip):
    print(x,role[x],cost[x])
print(sum(cost[x] for x in skip))
