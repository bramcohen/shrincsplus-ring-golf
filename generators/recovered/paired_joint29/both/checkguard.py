"""Check both components of the broad terminal envelope by integer comparison
with every possible compact terminal state. This is a separate audit of the
integer screen, not a proof of the rank histogram itself.
"""
from pack_join_shallow_capped import *
def powers(n):
 a=[1]
 for _ in range(73):a.append(a[-1]*n)
 return a
powtable=[(powers(base-2048*a),powers(base-b),powers(base-4*b),powers(base-8*b)[:3],base-16*b,c,d) for a,b,c,d in term]
@cache
def prec(k,s,n,m,o):
 x=y=0
 for ka,sa,na,ma,oa,c,d in powtable:
  v=ka[k]*sa[s]*na[n]*ma[m]
  if o:v*=oa
  x+=c*v;y+=d*v
 assert min(x,y)>=0
 return x,y,2080800*base**(k+s+n+m+o)
@cache
def patterns(r):
 return {(x,y,z)for x in range(9)for y in range(9)for z in range(9)if N[x]+N[y]+N[z]<=r}
def audit(q):
 total=0
 for k in range(q+1):
  c=terminal(k,0,q-k,2 if q-k>=2 else 0,int(k<q),True)
  for x,y,z in patterns(q-k):
   v=final(q,k,x,y,z)
   assert c[1]>=v[1] and c[2]>=v[2],(q,k,x,y,z,v,c)
   total+=1
 return total
for q in sorted(set(int(x['q'])for x in csv.DictReader(open('pack_join_shallow_expanded.csv')))):
 print(q,audit(q),capped.cache_info().currsize,flush=True)
