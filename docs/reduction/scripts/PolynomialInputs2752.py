"""Reprice the shared polynomial inputs after TreeGroups."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('TreeGroups2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
poly = 'Alias29TreePoly'
mul = 'Alias29TreeMul'
inputs = 'Alias29TreePolyInputs'
g[inputs] = set(g[poly])
for x in sorted(before):
    if poly in g[x]:
        print(x)
        g[x].remove(poly)
        g[x].add(inputs)
assert reach() == (before - {poly}) | {inputs}
for x in (mul, poly, 'SignHalfUpper2752'):
    print(x,role[x],cost[x])
print(cost[mul] + cost[poly])
