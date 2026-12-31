"""Both extended meter edges measured after the outside ledger."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model=runpy.run_path(str(Path(__file__).with_name('OutsideLedger2752.py')))
g,reach,cost,role,roots=(model[k] for k in ('g','reach','cost','role','roots'))
before=reach()
p='Uniform2754TransportBottomDriver'
for client,old in [('Bound','Bound'),('BaseB','Posted')]:
    edge=g['Uniform2752FinalPExtMeter'+client]
    edge.remove(p+'OuterMeter'+old)
    edge.add(p+'LiveDigest')
    drop=before-reach()
    print(len(roots),len(drop),sum(cost[n] for n in drop))
for k in sorted({role[n] for n in drop}):
    print(k,sum(role[n]==k for n in drop),sum(cost[n] for n in drop if role[n]==k))
print(sha256(('\n'.join(sorted(drop))+'\n').encode()).hexdigest())
