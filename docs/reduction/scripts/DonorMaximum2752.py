"""Compare the full expansion with all eight later donor fields."""
from pathlib import Path
import sys
from math import prod

sys.path.insert(0, str(Path(__file__).resolve().parent))
from FrontPrices2752 import rows
import Uniform2754WorkerThreeEarlyPrices as P
import Uniform2754WorkerThreeEarlyWave as wave

cs=wave.coverage(29)
from collections import Counter
import re
words={}
for line in (Path(sys.argv[1])/'Uniform2752RetainedDonor.lean').read_text().splitlines():
 if m:=re.match(r'def donorRow(\d+) ',line):e=int(m[1])
 if m:=re.match(r'  if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\) else',line):
  for b in range(2):words[e,int(m[1]),b]=int(m[3-b],16)
hist=Counter();win={}
n=err=0
for e,j,b,_,word,(_,prices,_,_) in rows(Path(sys.argv[1])):
 def p(t):return (word>>(16*t))%65536
 for t in range(j+1,36):
  c=cs[t]
  code,row,trs=P.expansion(29,c)
  Y=[max(32,p(t+9-i),p(t+10-i) if i else 0) for i in range(8)]
  m=[prod(Y[i] for i in k) for k in code]
  h=(max(32,p(t))+max(32,p(t+1)))*2**128+sum(f*m[k] for k,f in row)
  g=[a*b for a,b in zip(Y,P.SHAPE)]
  large={}
  for k,terms in trs:
   v=sum(m[i]*f for i,f in terms)
   a=P.ceildiv(v,prod(g[i] for i in k))
   large[len(k)]=max(large.get(len(k),(0,())),(a,k))
  f,k=max((P.root(P.ceildiv(a*(2**45)**d,h),d),k) for d,(a,k) in large.items())
  assert f<2**27
  hist[k]+=1
  win.setdefault(c,set()).add(k)
  n+=1
  if any(P.ceildiv(a*f,2**20)!=(words[e,j,b]>>(26*(10*t+2+i)))%2**26 for i,a in enumerate(g)):err+=1
assert (n,err,len(hist))==(10134,0,16)
print(n,err,len(hist))
for c in sorted(win):print(c,sorted(win[c]))
