"""Exact late reserves. Inputs are independent of retained numerical evaluations."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from functools import cache
from math import ceil,comb,log10
import csv,sys
weights={}
for r in csv.DictReader(open('alias29_high_totals.csv')):
    u,q=int(r['width']),int(r['q'])
    if F(r['weight']):weights[u,q]=F(r['weight'])
targets=Counter()
for (u,q),w in weights.items():
    e=q if q<=37 or q>=54 else next(e for e in (40,44,49,53) if q<=e)
    targets[0,u,e]+=w*F(2048,2045)**(e-q)
for r in csv.DictReader(open('alias29_high_totals.csv')):
    if F(r['retained_group'] or '0'):
        targets[1,int(r['width']),int(r['q'])]=F(r['retained_group'])
def epsilon(part,u,q,w):
    exponent=46 if not part and 38<=q<=53 else max(28,ceil(14+log10(float(w))))
    return F(1,10**exponent)
def reserves():
    ns={}
    src=Path('Uniform2754ChainRepairPhysicalBulkDebit.py').read_text().split('rows=[]')[0]
    exec(src,ns)
    physical=ns['ns']
    qualify=physical['qualify']
    tail=ns['states'][6]
    tests=ns['tests'][5]
    assert tests>0
    J,H=physical['J'],physical['H']
    # The combined terminal inequality is checked against the same T table used by the join.
    if len(sys.argv)>2:
        import numpy as np
        from math import perm,factorial
        T=np.fromfile(Path(sys.argv[2])/'rankterminal.bin','<f8').reshape(79,79)
        v=sum(F(T[k,h])*F(perm(77,k+h),2048**(k+h)*factorial(k)) for k in range(78)for h in range(78-k))
        print('terminal projection',float(v),'relative allowance',float(F(1,2**25)/v))
        assert v<F(1,2**25)
    rows=[]
    for (part,u,q),w in sorted(targets.items()):
        maxe=36 if part else 32
        ratio=F(1,2**25)
        p=comb(q,29)*(qualify(u,12)**29*ratio+sum(qualify(u,e)**29 for e in range(16,maxe+1,4)))
        # Prior grant phases terminate by date 32 or 36.
        # Projected omissions may forget all other conditions and require only GuardT.
        places=ns['places']+(maxe//4-7)*(tail+tests)
        omit=places*F(2)**(-140+max(0,(q-30)//3)-2*(u.bit_length()-5))*F(2*q,1024 if part else 2048)
        nOrdered=10*J+(3 if part else 4)*8*H
        ordered=nOrdered*epsilon(part,u,q,w) if part or q<=53 else 0
        rows.append((part,u,q,w,*(ceil(w*y*2**20)for y in (p,ordered,omit))))
    keys=('physical','ordered','projected')
    for i,k in enumerate(keys):
        print(k,[sum(r[4+i]for r in rows if r[0]==a)/2**20 for a in [0,1]])
    print('all reserves',sum(sum(r[4:])for r in rows)/2**20)
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x')as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(('part','width','q','weight',*keys));w.writerows(rows)
if __name__=='__main__':reserves()
