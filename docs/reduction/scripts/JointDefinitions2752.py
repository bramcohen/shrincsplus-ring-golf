"""Reprice the shared word definitions after LivePick."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model=runpy.run_path(str(Path(__file__).with_name('LivePick2752.py')))
g,reach,cost,role,roots=(model[k] for k in ('g','reach','cost','role','roots'))
before=reach()
for client in ('Alias29ColumnFamilyTopWire','VerifierLayerWire','Uniform2752FinalPExtMeterRates'):
    g[client].remove('Alias29JointWord')
    g[client].update(['Alias29TreeKeyLeaf','Alias29SrSpec'])
    drop=before-reach()
    print(len(roots),len(drop),sum(cost[n] for n in drop))
for k in sorted({role[n] for n in drop}):
    print(k,sum(role[n]==k for n in drop),sum(cost[n] for n in drop if role[n]==k))
print(sha256(('\n'.join(sorted(drop))+'\n').encode()).hexdigest())
