"""Minimum unrestricted early plus middle charge for each count of endpoints."""
import re
import sys
from fractions import Fraction as F
from math import comb,ceil
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from Uniform2754WorkerThreeEarly import weights,T

src=HERE.parents[2]/"src"
txt=(src/"Uniform2752LargeOriginalCaps.lean").read_text()
a=[list(map(int,x.split(','))) for x in re.findall(r'\[([0-9, ]{20,})\]',txt)]
assert len(a)==6 and all(len(x)==17 for x in a)
a[1][0]-=1518252
a[4][0]-=29459
assert sum(map(sum,a))==388974387+9256927
W=weights()
def spill(u,n):
    return (F(comb(n,34),u**34)+F(comb(n,19),(16*u)**19)
            +F(n*10*comb(n,13),512*2048**13)+F(11*comb(n,15),1024**15))
assert sum(W[u,n]*spill(u,n) for u,n in W if n<=45)<=21242
def row(q,r):
    x=F()
    for k,u in enumerate((16,32,64)):
        x+=W[u,q]/W[u,r]*(F(u,u-1)**(r-q)*a[k][r-29]
             +F(8*u,8*u-1)**(r-q)*(a[k+3][r-29]+W[u,r]*spill(u,r)))
    return x


dates=[list(map(int,x.split(','))) for x in re.findall(r'\[([0-9, ]{20,})\]',
       (src/"Uniform2752LargeDateCaps.lean").read_text())]
assert len(dates)==24 and sum(map(sum,dates))==114961936

def final(q,r):
    return sum(W[u,q]/W[u,r]*F(8*u,8*u-1)**(r-q)*sum(v[r-29] for v in dates[k::3])
               for k,u in enumerate((16,32,64)))

def optimal(charge):
    dp={28:{0:(0,())}}
    for r in range(29,46):
        dp[r]={}
        value=0
        for q in range(r,28,-1):
            value+=charge(q,r)
            for c,(total,path) in dp[q-1].items():
                cur=(total+value,path+(r,))
                if c+1 not in dp[r] or cur<dp[r][c+1]:
                    dp[r][c+1]=cur
    return dp[45]

early=optimal(row)
late=optimal(final)
print('S1b endpoints, final endpoints, deep ticks, L cap, retained loads')
for c,(a1,p) in sorted(early.items()):
    for b,(a2,h) in sorted(late.items()):
        d=5284316+ceil(a1+a2)
        if d<=644184528:
            limit=F(5584610697-d,T)-1250-F(4271,2)
            print(c,b,d,int(limit*10)/10,p,h)
            break
print('final-only',[(b,ceil(v)) for b,(v,_) in sorted(late.items())[:6]])
print('S1b only',[(c,5284316+114961936+ceil(early[c][0])) for c in (9,10,11)])

for c,b,d,deciticks in [(17,17,518498808,14459),(10,17,609093949,13595),
                        (10,6,625560779,13438),(11,5,611160586,13575),
                        (12,4,628347604,13411)]:
    assert d==5284316+ceil(early[c][0]+late[b][0])
    assert d+T*(1250+F(4271,2)+F(deciticks,10))<=5584610697
