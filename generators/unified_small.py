"""Join by (t, width, q) and size of complete reconstruction. All costs in millionths of G."""
from cohort_price import readcsv,math,csv,prefix
from u34_gap_all import init_scale
from collections import defaultdict
from functools import cache
def load(src):
 d={}
 for line in open(src):
  t,q,k,m,*v=line.split()
  d[int(t),int(q),int(k),int(m)]=list(map(float,v))
 return d
@cache
def g(w,t):
 return float(max(init_scale(w,h)for h in range(t,46)))
def run():
 F=[load('unified_small_'+x+'.txt')for x in ('81','91','90')]
 by=defaultdict(lambda:[0.]*3)
 seen=set()
 old={(int(r['t']),int(r['width']),int(r['q']),int(r['k'])):r for r in readcsv('suffix_centers')}
 rel=0.
 for line in open('unified_small_prefix.txt'):
  t,w,q,k,m,*data=line.split()
  t,w,q,k,m=map(int,(t,w,q,k,m))
  assert (t,w,q,k,m) not in seen
  seen.add((t,w,q,k,m))
  out=by[t,w,q,m]
  a=[float(x)*g(w,t)**(m+h) for h,x in enumerate(data)]
  r=old[t,w,q,k]
  for h,x in enumerate(a):
   b=2*float(r[f'A{m+h}'])
   if x>b:rel=max(rel,(x-b)/max(x,1.e-300))
  for i,c in enumerate(F):
   v=c[t,q,k,m]
   assert len(v)==len(a)==q-k-m+1 and min(v)>=0 and min(a)>=0
   out[i]+=math.fsum(x*2048**h*y for h,(x,y) in enumerate(zip(a,v)))
 print('largest excess vs old envelope',rel)
 assert rel<1.e-8
 with open('unified_small.csv','w')as f:
  out=csv.writer(f)
  out.writerow(['t','width','q','m','full256','full512','direct512'])
  for t in range(8,25,4):
   for w,q in sorted(prefix):
    for m in range(3,6):
     for k in range(q-m+1):assert (t,w,q,k,m) in seen
     v=by[t,w,q,m]
     assert v[0]>=v[1]>=v[2]>=0
     out.writerow([t,w,q,m,*v])
 for t in range(8,25,4):
  for m in range(3,6):
   a=[v for k,v in by.items()if k[0]==t and k[-1]==m]
   assert len(a)==84
   print(t,m,*[math.fsum(x)for x in zip(*a)])
if __name__=='__main__':run()
