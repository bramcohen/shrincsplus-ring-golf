"""Replay the fold interface on the graph after the interior signer redirects."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('SignerInterior2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
# JointDefinitions is represented by its imports at all three users.
key = 'Alias29TreeKeyLeaf'
clients = {x for x in before if key in g[x]}
assert clients == {'Alias29ColumnFamilyTopWire','VerifierLayerWire','Uniform2752FinalPExtMeterRates'}
for x in clients:
    g[x].remove(key)
    g[x].update(['Alias29TreeField', 'Alias29TreeLeafRun'])
g['Alias29TreeLeafBase'].remove('Alias29TreeFoldRun')
g['Alias29TreeLeafBase'].add('Alias29TreeFoldPost')
g['Alias29TreeLeafCodes'].add('Alias29TreeFoldRun')
drop = before - reach()
assert drop == {key, 'Alias29TreeLeafCodes', 'Alias29TreeFoldRun'}
for x in sorted(drop):
    print(x, role[x], cost[x])
extra = len('import Alias29TreeField\nimport Alias29TreeLeafRun\n') - len('import '+key+'\n') + 1
print('imports', extra, 'net', sum(cost[x] for x in drop)-extra)
