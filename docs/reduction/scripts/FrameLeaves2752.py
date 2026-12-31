"""Recount the two import cuts after the mask split in the same frozen graph."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy
from hashlib import sha256
with redirect_stdout(StringIO()):
    model=runpy.run_path(str(Path(__file__).with_name('MaskCore2752.py')))
g,reach,cost,role,roots=(model[k] for k in ('g','reach','cost','role','roots'))
before=reach()
for m,old,leaves in [
    ('Uniform2754ImagesTapes','Uniform2754CallsRenew',{'Alias29Concrete','Uniform2754DrawLayout'}),
    ('Uniform2752DigestStep','Uniform2754CallsCensus',
     {'Uniform2754CallsWidth','Uniform2754FailureStage','Uniform2754CallsDraw'})]:
    g[m].remove(old)
    g[m].update(leaves)
    drop=before-reach()
    print(len(roots),len(drop),sum(cost[n] for n in drop))
for k in sorted({role[n] for n in drop}):
    print(k,sum(role[n]==k for n in drop),sum(cost[n] for n in drop if role[n]==k))
print(sha256(('\n'.join(sorted(drop))+'\n').encode()).hexdigest())
