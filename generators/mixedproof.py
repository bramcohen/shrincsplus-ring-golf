"""Exact drop and physical route checks for mixed four-digit replacements."""
from mixedgroups import *
@cache
def transition(width):
 # state indexed by initial ring difference, accumulating dropped and sent masks
 ans=[]
 for d in range(2049):
  state={(d,0,0):1}
  for j in range(width):
   new=Counter()
   for (delta,a,b),n in state.items():
    for t,h in product(range(2),repeat=2):
     after=(2*delta+h-t)%2049
     free=int((2*delta+h-(1-t))%2049==0)
     send=int((2*delta+t-h)%2049==0)
     new[after,a+(free<<j),b+(send<<j)]+=n
   state=new
  ans.append(list(state.items()))
 return ans
@cache
def priceTable(k,r):
 sums,wt=rank(k,r)
 z=(1<<len(caps[k]))-1
 m={}
 for row in transition(len(caps[k])):
  for (_,x,y),_ in row:
   if (x,y) in m:continue
   if y:m[x,y]=int(prob(k,r,x,y)*r**3)
   else:m[x,y]=r*sum(n*a[z^x]for n,a in zip(wt,sums))
 return m
def physical(seq,rs):
 v=[1]*2049
 for k,r in reversed(list(zip(seq,rs))):
  p=priceTable(k,r)
  v=[sum(n*p[x,y]*v[d]for (d,x,y),n in row)for row in transition(len(caps[k]))]
 return v
def detail(a,b):
 r=[x/y for x,y in zip(a,b)]
 return dict(worstBits=-log2(max(r)),worstStart=r.index(max(r)),sameBits=-log2(r[0]),uniformBits=-log2(sum(a)/sum(b)),losses=sum(x>y for x,y in zip(a,b)))
def exact():
 rows,U,poly=data()
 # Certificate for corresponding-drop failure. Let e=427-3*verification contribution.
 # Necessary if all three groups jointly dominate every corresponding drop:
 # product y1[3]/x1[3] <=1 and product y3[11]/x3[11] <=1; sum(e)>=0.
 # Every possible group satisfies u*v^21 > (1007646/1000000)^e, so this is impossible.
 B=F(1007646,1000000)
 worst=None
 for (seq,n),p in zip(rows,poly):
  u=F(p[0][3],base[0][3]);v=F(p[2][11],base[2][11])
  delta=u*v**21/B**(427-3*n)
  worst=delta if worst is None else min(worst,delta)
 assert worst>1,worst
 print('exact denominator-separation factor',float(worst),flush=True)
 A=((8,13),(7,12),(8,13));B=((8,14),(7,11),(8,14))
 seq=A+A+B
 fs=tuple(cost(u,list('AB')+list(seq))for u in (16,32,64))
 v=2240-3*136+sum(map(contribution,seq));slack=price(fs)
 assert v*5024<=4121*2755 and slack>=0
 result=dict(seq=seq,slack=slack,verify=v,cost=fs,correspondingCertificate=float(worst))
 avgBits=[];corrBits=[]
 for m in range(1,5):
  for k in set(seq):assert [F(x,R[A.index(k) if k in A else B.index(k)]**(m+1)) for x in fast(k,R[A.index(k) if k in A else B.index(k)])[m-1]]==joint(k,R[A.index(k) if k in A else B.index(k)],m)
  x=powers('M'*12,[255]*12,m);y=powers(seq,R*3,m)
  assert y[-1]==x[-1] and all(p<q for p,q in zip(y[:-1],x[:-1]))
  avgBits.append([-log2(a/b)for a,b in zip(y[:-1],x[:-1])])
  corrBits.append([-log2(a*a*b/c**3)for a,b,c in zip(powers(A,R,m)[:-1],powers(B,R,m),base[m-1])])
 result['averagedBits']=avgBits;result['correspondingBits']=corrBits
 print([min(x)for x in avgBits],[min(x)for x in corrBits],flush=True)
 old=physical('M'*4,[255]*4)
 base36=physical('M'*12,[255]*12)
 result['physical']={}
 for name,g in [('A',A),('B',B),('AAB',A+A+B),('ABA',A+B+A),('BAA',B+A+A)]:
  z=detail(physical(g,R*len(name)),old if len(name)==1 else base36)
  print(name,z,flush=True);result['physical'][name]=z
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':exact()
