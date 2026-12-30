"""Generate checked gather shelves. Pass private source directory, output and shelf numbers."""
from pathlib import Path
import hashlib
import re
import sys

src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
prefix='Alias29ContactsPairGather'

def load(name):
    for root in (src,Path('src')):
        path=root/(prefix+'Pool'+name+'.lean')
        if path.is_file():
            return path.read_bytes()
    raise FileNotFoundError(name)

for key in sys.argv[3:]:
    parts=[key]+([key+'Front',key+'Back'] if key in ('42','52') else [])
    inputs=[load(k) for k in parts]
    raw=b''.join(inputs)
    original=raw.decode()
    defs=[]
    proofs=[]
    tests=[]
    a,e=map(int,key)
    u,b=[(16,0),(16,1),(32,1),(64,1),(16,2),(16,9)][a]
    for l in range(7-e):
        p=f'packet{key}{l}'
        data=f'{u} {b} {e} {l}'
        head=f'theorem {p}_ok (i o : Bool) : agrees {data} i o ({p} i o) := by'
        assert head in original
        for j in ('00','01','10','11'):
            assert f'def {p}_{j} := trio ' in original
            assert f'theorem {p}_{j}_ok : agrees {data} ' in original
        defs.append(f'def {p} := gatherRead (eval% gatherData {data})')
        proofs.append(head+f'\n  cases i <;> cases o <;> decide +kernel\n#print axioms {p}_ok')
        tests.append(f'theorem same{p} (i o : Bool) : Trial{key}.{p} i o = {p} i o := by\n  cases i <;> cases o <;> rfl\n#print axioms same{p}')
    intro='''import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
'''
    end='end Alias29.PairLite\n'
    body=intro+'\n'.join(defs+proofs)+'\n'+end
    (out/(prefix+'Quad'+key+'.lean')).write_text(body)
    print(key,','.join(hashlib.sha256(x).hexdigest() for x in inputs),hashlib.sha256(body.encode()).hexdigest(),len(raw),len(body.encode()),len(defs))
    if key in ('50','40'):
        audit=f'import {prefix}Pool{key}\n'+intro+f'namespace Trial{key}\n'+'\n'.join(defs)+f'\nend Trial{key}\n'+'\n'.join(tests)+'\n'+end
        (out/('ShrinkGatherAudit'+key+'2752.lean')).write_text(audit)
