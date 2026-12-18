"""Check all 66 exact opening results against the proposed ticks. Use --partial during a run."""
from pathlib import Path
from fractions import Fraction
from math import ceil
from Uniform2754ChainOrderedProofNativeFine import weight
import csv,re,sys
offers=[list(map(int,s.split(','))) for s in re.findall(r'=> \[([0-9, ]+)\]',Path('Uniform2753Tail.lean').read_text())]
seen=set()
rows=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    q,w,x,d=map(int,line.split())
    assert d==w**q*4096**q*4*(16*2025)**(q+1)*2**(72+11*q)
    assert (q,w) not in seen
    seen.add((q,w))
    target=offers[[16,32,64].index(w)][q-1]
    rate=weight(w,q)
    assert isinstance(rate,Fraction)
    charge=ceil(Fraction(x,d)*rate*2**20)
    rows.append((q,w,target,charge,charge-target))

old={(int(r['load']),int(r['width'])):int(r['actual']) for r in csv.DictReader(open('Uniform2753Joint.csv'))}
reuse={(int(n),int(u)) for _,n,u in (r.split() for r in open('/tmp/primaryStates/checkjoint/share5.log'))}
assert all(x==old[q,w] for q,w,t,x,d in rows if (q,w) not in reuse)
diff=[(old[q,w]-x,q,w) for q,w,t,x,d in rows if (q,w) in reuse]
print(len(rows),'tested',len(diff),'reused',sum(d>0 for d,q,w in diff),'lower',sum(d<0 for d,q,w in diff),'higher',sum(d for d,q,w in diff)/2**20,'net improvement',min(diff),max(diff))
