"""All-real-label layer 1 direct failure moment including initial rate correction."""
from fractions import Fraction as F
from itertools import product
from math import comb
from decide import specs
from unified_small import g
from high_cap_menu import menu
from u34_gap_all import init_scale
from functools import cache
caps,s,w=specs('Uniform12')[0][0]
hist=[0]*(caps[0]+1)
for word,n in zip((x for x in product(*(range(y+1) for y in caps))if sum(x)==s),w):hist[word[0]]+=n
@cache
def num(c):
 return sum(n*sum(hist[:i])**c for i,n in enumerate(hist))
@cache
def first(u,q):
 a=[0]*(q+1)
 b=2*sum(w)
 for c in range(q+1):
  row=[1]+[0]*q
  for j in range(q):
   for h in range(j+1,0,-1):row[h]+=row[h-1]*h*(2 if j<c else 1)
  wt=comb(q,c)*(u-1)**(q-c)*num(c)*b**(q-c)
  for i,v in enumerate(row):a[i]+=v*wt
 rate=max(init_scale(u,t)for t in range(1,47))/2048
 return [F(v,sum(w)*(u*b)**q)*rate**h for h,v in enumerate(a)]
if __name__=='__main__':
 old={(int(u),int(q)):list(map(float,z)) for u,q,t,*z in map(str.split,open('high_extend_normmom.txt')) if t=='1'}
 assert len(old)==32
 for u,q in menu('32'):
  row=first(u,q)
  assert abs(float(row[0])/old[u,q][0]-1)<1e-11
  print(u,q,1,*map(float,row))
