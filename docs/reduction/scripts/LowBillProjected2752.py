"""Kernel-target inventory in CPU microseconds before new cuts."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
from itertools import accumulate
from collections import Counter
import re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D
from WalkPanelCounts2752 import shape
from AreaVariableWidth2752 import counts,groups
from LowBillKernel2752 import rank

def direct(q):
    pref=sum((1+(x>0))*sum((r+1 if r<6 else 1) for r in range(min(c,25)+1))
             for c in range(q+1) for x in range(q-c+1))
    rear=front=0
    for k in range(q+1):
        for j in range(k+1):
            a=k-j
            for b in range(min(q-k,25)+1):
                fine=k<5 and j+b<6
                for w in range(q-k-b+1):
                    rear+=2*(a+1)*(17 if fine else 2)
                    for d in range(q-k-b-w+1):
                        regs=int(w<=12)+int(w<=12 and d<=12 and d+w>12)+int(w+a>12)
                        front+=regs*(16 if fine else 2)+2*int(not w and not fine)
    return 74*(8*pref+rear+front)

def walk(q):
    panels=sum((1+3*(x>0))*(1+4*(q-x-c)) for c in range(6,q+1) for x in range(q-c+1))
    minimum=2 if q<=7 else int(q<=19)
    fee=0
    for c in range(q-minimum+1):
        n=q-c-minimum
        fee+=shape(c,7)[1]*sum((1+(p>0))*comb(n-p+2,2) for p in range(min(n,25)+1))
    return 36*60*panels+F(10*fee,3)

def interior():
    src=D.git("show",D.MAIN+":src/Uniform2752InteriorBandPlan.lean")
    pairs=re.findall(r"\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",src)
    for k,q,a,b in pairs:
        k,q=int(k),int(q)
        cases=[]
        for t,raw in enumerate((a,b)):
            for j in range(5-k if t else 1,28):
                digit=int(raw,16)//6**j%6
                cases.extend([D.profile(j,t)]*(1+sum(e<q for e in D.MENU[digit])))
        for off in range(0,len(cases),100):
            w=sum(cases[off:off+100],Counter())
            yield ('I',k,q,off),10*(9*w['visited']+2*w['mix'])*F(3877465150,3919197340)

def area():
    for L in range(7,37):
        D=2 if L<=8 else 8 if L<=16 else 16
        S=17 if L<=8 else 20
        p=[[0]+list(accumulate(a-b for a,b,_ in counts(g))) for g in (L-1,L)]
        path=groups(L,[x+y for x,y in zip(*p)],150,2)[-1]
        end=0
        for k,w in enumerate(path):
            end=min(2049-L,end+w*D)
            for j,skip in enumerate(p):
                for tag in range(2):
                    yield ('A',L,tag,j,k),end*(F(180000000,29056)+150*max(w-S,0))-55*skip[end]

def main():
    data={('D',q):direct(q) for q in range(3,29)}
    data.update({('W',q,w):walk(q) for q in range(6,29) for w in (16,32,64)})
    data.update(interior())
    data.update(area())
    late=[(t,n,k) for t,n,k,*_ in rank(Path(sys.argv[1])) if n.startswith('LateDirect')]
    total=sum(t for t,_,_ in late)
    assert len(late)==281
    data.update({('P',k):t*6000000000/total for t,n,k in late})
    for t in 'DWIPA':
        rows=[v for k,v in data.items() if k[0]==t]
        print(t,len(rows),round(sum(rows)),round(max(rows)))
    for i,(k,t) in enumerate(sorted(data.items(),key=lambda p:(-p[1],p[0]))[:30]):
        print(i+1,*k,round(t))
if __name__=='__main__':
    main()
