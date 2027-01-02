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
W=weights([(k,n) for k in range(3) for n in range(7,29)])

def fee(u,n):
    return W[u,n]/(u**n*4096**n*4*(16*2025)**(n+1)*2**72*2048**n)
assert all(ceil(fee(u,n)*N[u,n])<=B[u,n] for u,n in W)
base=sum(B[x] for x in W)
fixed=sum(B.values())+89609654+384789314

def solve(j,alpha):
    best={0:(0,())}
    for u in (16,32,64):
        dp={6:best}
        for m in range(7,29):
            dp[m]={}
            total=0
            for n in range(m,6,-1):
                factor=alpha+(1-alpha)*F(comb(n,j),comb(m,j))
                total+=ceil(fee(u,n)*N[u,m]*factor/(2**38*(u-1))**(m-n))
                for c,(v,cuts) in dp[n-1].items():
                    cand=v+total,cuts+((u,m),)
                    if c+1 not in dp[m] or cand<dp[m][c+1]:
                        dp[m][c+1]=cand
        best=dp[28]
    return {c:(v-base,cuts) for c,(v,cuts) in best.items()}

for j,alpha in [(1,F(1)),(1,F(1,2)),(1,F(0)),(2,F(1,2)),(2,F(0)),(3,F(0))]:
    result=solve(j,alpha)
    if alpha==1:
        assert (result[24][0],result[25][0])==(195974276,166991343)
    for L in (F(1326),F(13272,10),F(13509,10),F(13984,10),F(14459,10)):
        c=min(c for c,(v,_) in result.items() if fixed+v<=L*T)
        print(j,alpha,L,c,result[c][0],result[c-1][0])
    if alpha==1:
        print(result[c][1])
