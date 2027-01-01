"""Keep the seed projection and cost predicate separate from tree execution."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('FoldHeader2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
for x in sorted(before):
    for old in ('Alias29TreeField','Alias29TreeCoefRun'):
        if old in g[x] and x != 'Alias29TreeField':
            print(x, old)
            g[x].remove(old)
            g[x].add('Alias29TreeCoef')
drop = before - reach()
assert drop == {'Alias29Tree'+n for n in
                'Data LeafPos Stack Invariant Place Calls Round Field CoefRun'.split()}
for x in sorted(drop):
    print(x,role[x],cost[x])
for r in sorted({role[x] for x in drop}):
    print(r,sum(cost[x] for x in drop if role[x]==r))
print(sum(cost[x] for x in drop))
