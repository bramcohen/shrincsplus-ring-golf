"""Separate the folded header and simulation bind from the leaf loop."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('TreeInputs2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
for x in ('Alias29TreeDouble','Top2752Leaves'):
    g[x].remove('Alias29TreeLeafSim')
    g[x].add('Alias29TreeFold')
assert 'Alias29TreeDoubleRun' not in before
drop = before - reach()
assert drop == {'Alias29Tree'+n for n in ('LeafSim','LeafStep','LeafBase','FoldPost')}
for x in sorted(drop):
    print(x,role[x],cost[x])
print(sum(cost[x] for x in drop))
for x in ('Alias29TreeFold','Alias29TreeDouble','Top2752Leaves'):
    print(x,role[x])
