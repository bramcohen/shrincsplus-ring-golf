"""Conditional late-block prices with an endpoint low-count mass cap."""
from fractions import Fraction as F
from math import comb,ceil
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from Uniform2754WorkerThreeEarly import weights,T

src=(HERE.parents[2]/"src"/"LateDirectSixFees.lean").read_text()
def read(s):
    ans={}
    for k,row in re.findall(r"\| (\d) => \[([^]]+)\]",s):
        values=[int(v.strip(),0) for v in row.split(',')]
        assert len(values)==28
        for n,v in enumerate(values,1):
            ans[16<<int(k),n]=v
    assert len(ans)==84
    return ans
N,B=map(read,src.split("def ticks"))
assert sum(B.values())==723140559
W=weights([(k,n) for k in range(3) for n in range(3,29)])


path=HERE.parents[2]/"src"
proj=(path/"Uniform2754ChainLateProofDpSharedRows.lean").read_text()
Y=dict(B)
for j,k,i,p in re.findall(r'⟨(\d+), (\d+), (\d+), (\d+), sharedCharge',proj):
    Y[16<<int(k),int(i)+1]+=int(p)
assert sum(Y.values())==723140559+89609654,sum(Y.values())
def solve(shared,first):
    best={0:(sum(Y[u,n] for u in (16,32,64) for n in range(3,first)),())}
    for widths in ([(16,32,64)] if shared else [(16,),(32,),(64,)]):
        dp={first-1:best}
        for m in range(first,29):
            dp[m]={}
            for n in range(m,first-1,-1):
                cost=sum(ceil(Y[u,m]*W[u,h]/W[u,m]*F(512,511)**(m-h))
                         for h in range(n,m+1) for u in widths)
                for c,(v,p) in dp[n-1].items():
                    cand=(v+cost,p+((widths[0],m),))
                    if c+1 not in dp[m] or cand<dp[m][c+1]:
                        dp[m][c+1]=cand
        best=dp[28]
    return best
for shared in (True,False):
    for first in (7,3):
        best=solve(shared,first)
        print(shared,first,[(s,min(c for c,(v,p) in best.items() if (v+384789314)*10<=s*T)) for s in (11440,13260,13595,14459)])
        for s in (13595,14459):
            c=min(c for c,(v,p) in best.items() if (v+384789314)*10<=s*T)
            print(c,best[c][0]+384789314,best[c][1])

# Post-RS-08 gross frame inventory at 696ed294df50, ordered by q=7..28.
frame=[0]*7+[24945,30918,36394,38683,46841,48764,50812,62867,65797,
             68203,70333,73226,76187,78884,81342,84504,87426,90143,
             93311,96428,100087,102931]
front={2:[(384789314,0,())]}
for m in range(3,29):
    opts=[]
    charge=0
    for n in range(m,2,-1):
        charge+=sum(ceil(Y[u,m]*W[u,n]/W[u,m]*F(512,511)**(m-n))
                    for u in (16,32,64))
        opts.extend((price+charge,size+frame[m],path+(m,))
                    for price,size,path in front[n-1] if (price+charge)*10<=14459*T)
    keep=[]
    for p,s,cuts in sorted(opts):
        if not keep or s<keep[-1][1]:
            keep.append((p,s,cuts))
    front[m]=keep
for s in (11440,13260,13595,14459):
    p,used,cuts=min((x for x in front[28] if 10*x[0]<=s*T), key=lambda x:x[1])
    print("frame",s,p,sum(frame)-used,cuts)
