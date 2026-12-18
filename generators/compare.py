"""Same wire and digest cardinality. Construction screen, not a game bound."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import log2,prod
from functools import cache
import re,sys
base=Path(__file__).resolve().parents[1]
r=base/'root64/reserve.py'
env={'__file__':str(r)}
exec(compile(r.read_text().split('lo, hi = 0, 100000')[0],str(r),'exec'),env)
ref=env['rows'][:]
src=(base.parent/'integration/full_bound/relative4097/aligned/Match_CodeWBase.lean').read_text()
weights=list(map(int,re.search(r'def wtM : List Nat := \[([^\]]+)\]',src)[1].split(',')))
assert sum(weights)==255
caps={'A':[5,6,8,8],'B':[6,7,7,4],'M':[8,8,6],'E':[8]*4,'S':[7]*4}
total=dict(A=8,B=9,M=9,E=12,S=11)
U=(16,32,64)
old=(717126,728876,746291)
def schedule(u,n,e):
 # Replace groups of four M codes by three four-step codes.
 if n==3:return 'AB'+'E'*e+'S'*(9-e)
 return ('AMBM' if u==16 else 'MMBA')+'M'*(8-4*n)+'E'*e+'S'*(3*n-e)+'MM'
def cost(u,seq):
 c=sum((caps[k] for k in seq),[])
 assert len(c)==44
 return 2*u-2+sum((512 if d==44 else min(u<<d,2049))*(v+1) for d,v in enumerate(c,1))+512*146
def price(fs):
 env['rows']=ref[:]
 for i,j in [(1,0),(2,1),(3,2),(15,2)]:env['rows'][i]+=fs[j]-old[j]
 lo,hi=-150000,150000
 while hi-lo>1:
  mid=(lo+hi)//2
  if env['price'](mid)[0]<65536:lo=mid
  else:hi=mid
 assert env['price'](lo)[0]<65536<=env['price'](hi,True)[0]
 return lo
def words(k):
 return [x for x in product(*(range(c+1)for c in caps[k])) if sum(x)==total[k]]
assert [len(words(k)) for k in 'ESM']==[375,284,len(weights)]
@cache
def collision(k,r):
 if k=='M':return F(sum(v*v for v in weights),255**2)
 n=len(words(k))
 a,b=divmod(r,n)
 return F(b*(a+1)**2+(n-b)*a*a,r*r)
@cache
def assign(triple):
 # Split the uniform integer in [0,255^4) by a mixed radix bijection.
 divs=[3**x*5**y*17**z for x,y,z in product(range(5),repeat=3)]
 def options():
  for i in divs:
   if i<375:continue
   for j in divs:
    l,t=divmod(255**4,i*j)
    if t or l<375 or j<375:continue
    yield prod(collision(k,r) for k,r in zip(triple,(i,j,l))), (i,j,l)
 return min(options())
def blockloss(n,e):
 seq='E'*e+'S'*(3*n-e)
 v=F(1)
 rad=[]
 for i in range(0,len(seq),3):
  p,rs=assign(seq[i:i+3]);v*=p;rad.extend(rs)
 assert prod(rad)==255**(4*n)
 return -log2(v/collision('M',255)**(4*n)),rad
def records():
 for n in range(4):
  for e in range(3*n+1):
   seq=schedule(16,n,e)
   fs=tuple(cost(u,schedule(u,n,e)) for u in U)
   verify=2240-4*n*34+48*e+43*(3*n-e)
   slack=price(fs)
   good=verify*5024<=4121*2755 and slack>=0
   if n==0:assert fs==old and slack==72094 and verify==2240
   bits,rad=blockloss(n,e)
   yield n,e,3*n-e,verify,slack,good,bits,fs,rad
if __name__=='__main__':
 for n,e,h,v,s,good,b,fs,ranks in records():
  print(n,e,h,v,s,'pass' if good else 'fail',round(b,5),*fs,*ranks)
