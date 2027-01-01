"""Measure the outside cost interface after both shared frame cuts."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    data=runpy.run_path(str(Path(__file__).with_name('FrameLeaves2752.py')))
g,reach,cost,role,roots=(data[k] for k in ('g','reach','cost','role','roots'))
before=reach()
for client in ('Uniform2754ChainRimLedger','Uniform2754OutsideTripleBalance'):
    g[client].remove('Uniform2754FinalBalance21')
    g[client].update(['Uniform2754FinalLoads21','Uniform2754OrdinaryHistoryOther'])
    drop=before-reach()
    print(len(roots),len(drop),sum(cost[n] for n in drop))
for k in sorted({role[n] for n in drop}):
    print(k,sum(role[n]==k for n in drop),sum(cost[n] for n in drop if role[n]==k))
print(sha256(('\n'.join(sorted(drop))+'\n').encode()).hexdigest())
