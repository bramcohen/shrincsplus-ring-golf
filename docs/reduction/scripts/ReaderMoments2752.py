"""Verify guard histogram shortcuts against the original fee tables."""
from collections import Counter
import csv
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C

raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8'
rows=[r for r in csv.DictReader(raw.decode().splitlines(),delimiter='\t')
      if r['retained']=='1' and re.fullmatch('Uniform2752FinalPProductGBankQ(9|1[0-9]|2[0-7])[AB]',r['module'])]
print(len(rows),sum(D(r['cpu']) for r in rows),sum(max(0,D(r['user'])-3)+max(0,D(r['sys'])-D('6.40')) for r in rows))
text=C.page('CellCommon')
base=C.Q(*(int(re.search(r'guardBase1'+k+r' : ℕ := (\d+)',text)[1]) for k in ('Num','Den')))
mean,hist=C.guard_inputs(text)
stats=Counter()
digest=sha256()
for (k,t),(den,row) in sorted(hist.items()):
    assert all(1<=x<=320 for x,c in row)
    m1=sum(c*x for x,c in row)
    m2=sum(c*x*x for x,c in row)
    print(k,t,len(row),den,m1,m2)
    for q in range(9,28):
        fees=C.guard_fees(q,mean,hist,base)[k]
        for r in range(1,49):
            p=k*base.numerator<<r
            d=q*base.denominator
            y=1020*p
            stats['terms']+=len(row)
            if 2*y<=d:
                stats['linear']+=1
                acc=4*y*(d*m1-y*den)
            elif 320*d<=2*y:
                stats['square']+=1
                acc=d*d*m2
            else:
                stats['mixed']+=1
                stats['left']+=len(row)
                acc=sum(c*((x*d)**2 if x*d<=2*y else 4*y*(x*d-y)) for x,c in row)
            assert acc>=0 and C.ceildiv(acc<<244,den*4*p*d*1040400)==fees[r][t]
            digest.update(f'{k} {t} {q} {r} {acc}\n'.encode())
print(stats,digest.hexdigest())
