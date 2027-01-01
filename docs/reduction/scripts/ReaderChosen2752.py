"""Check the finite 33-cell specialization and unchanged selected branch texts."""
import re,subprocess
from hashlib import sha256

def read(name):
    return subprocess.check_output(['git','show','6263f64d0:src/Uniform2752'+name+'.lean'],text=True)

def pred(src,name):
    formula=src.split('def '+name+' (k : Fin 3) (i : Fin 28) : Prop :=',1)[1].split('\n\n')[0]
    pattern=r'\(k.val = (\d+) ∧ (\d+) ≤ i.val ∧ i.val ≤ (\d+)\)'
    cases=re.findall(pattern,formula)
    assert re.sub(pattern,'',formula).strip()=='∨' and len(cases)==2
    return {(int(k),i) for k,l,h in cases for i in range(int(l),int(h)+1)}

cells=read('FinalPProductCellsAll')
scalar=read('FinalPProductScalarAllV2')
chosen=pred(read('ColumnsCellData'),'chosen')
old=pred(cells,'isProductCell')
assert len(chosen)==33 and len(old)==40 and chosen<old
assert old-chosen=={(0,5),(0,6),(0,7),(1,8),(1,9),(1,10),(1,25)}
digest=sha256()
for name in ['productPage','productExactOffers','productGuard','productScalar0','productValT','productRad']:
    src=scalar if name in ('productValT','productRad') else cells
    body=src.split('def '+name+' (',1)[1].split('\n\n')[0]
    arms={(int(k),int(i)):rhs for k,i,rhs in re.findall(r'^  \| (\d+), (\d+) => (.+)$',body,re.M)}
    assert set(arms)==(old if name!='productScalar0' else {p for p in old if p[1]>=8})
    assert '| _, _ =>' in body
    for k,i in sorted(chosen):
        tag=f'{i+1}_{16<<k}'
        assert tag in arms[k,i]
        digest.update(f'{name} {k} {i} {arms[k,i]}\n'.encode())
    print(name,len(arms),len(chosen))
roots=read('FinalPProductRootCostV5N').split('theorem rootCostV_product',1)[1].split('theorem rootCostV_chosen',1)[0]
calls=re.findall(r'exact rootCostV_(\d+_\d+)',roots)
assert calls==[f'{i+1}_{16<<k}' for k,i in sorted(old)]
print('roots',len(calls),len(chosen),digest.hexdigest())
