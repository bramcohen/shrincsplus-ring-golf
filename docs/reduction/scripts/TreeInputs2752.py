"""Separate the shared leaf computation and code inputs after ResidualImports."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('ResidualImports2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
# Represent new input files by their sole dependencies.
for x in sorted(before):
    if 'Alias29TreeLeafRun' in g[x]:
        print(x)
        g[x].remove('Alias29TreeLeafRun')
        g[x].add('Alias29TreeDouble')
for x, old in [('Alias29SrSpec','Alias29SrTwins'),('Alias29TreeFold','Alias29TreeChain')]:
    g[x].remove(old)
    g[x].add('Alias29TreeHash')
assert not {'Alias29TreeFoldRun','Alias29SrHash','Alias29SrModel'} & before
after = reach()
assert after < before
drop = before - after
for x in sorted(drop):
    print(x,role[x],cost[x])
for r in sorted({role[x] for x in drop}):
    print(r,sum(cost[x] for x in drop if role[x]==r))
print(len(drop),sum(cost[x] for x in drop))
