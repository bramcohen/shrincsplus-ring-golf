"""Two-helper slice. First follows the target, second starts uniform in the ring."""
from sweep import *
from collections import defaultdict
@cache
def rank(k,r):
 w=words(k)
 wt=weights if k=='M' else [(i+1)*r//len(w)-i*r//len(w)for i in range(len(w))]
 d=len(w[0])
 # For each target word cache how many rank labels pass a subset of coordinates.
 sums=[]
 for t in w:
  a=[0]*(1<<d)
  for x,n in zip(w,wt):
   i=sum(1<<j for j in range(d) if x[j]>=t[j])
   a[i]+=n
  for j in range(d):
   for i in range(1<<d):
    if not (i>>j&1):a[i]+=a[i|1<<j]
  sums.append(a)
 return sums,wt
@cache
def prob(k,r,free,send):
 # First helper always sends. Give extra ranks only on coordinates the second helper sends.
 m=((1<<len(caps[k]))-1)^free
 if not send:return masks(k,r,1)[m]
 sums,wt=rank(k,r)
 z=0
 for a,n in zip(sums,wt):
  # Inclusion/exclusion over positions not passed by the first helper.
  sub=send
  while True:
   inner=0
   f=sub
   while True:
    inner+=(-1)**f.bit_count()*a[(m^sub)|f]
    if not f:break
    f=(f-1)&sub
   z+=n*inner*a[sub]
   if not sub:break
   sub=(sub-1)&send
 return F(z,r**3)
def histories():
 states={(x,0,0):1 for x in range(2049)}
 for j in range(12):
  nxt=defaultdict(int)
  for (d,a,b),n in states.items():
   for t,h in product(range(2),repeat=2):
    v=(2*d+h-t)%2049
    free=(2*d+h-(1-t))%2049==0
    send=(2*d+t-h)%2049==0
    nxt[v,a+(free<<j),b+(send<<j)]+=n
  states=nxt
 hist=defaultdict(int)
 for (_,a,b),n in states.items():hist[a,b]+=n
 assert sum(hist.values())==2049*4**12
 return hist
def avg(seq,ranks,hist):
 d=0
 terms=[]
 for k,r in zip(seq,ranks):
  l=len(caps[k])
  assert prob(k,r,0,0)==collision(k,r)
  assert prob(k,r,0,2**l-1)==masks(k,r,2)[-1]
  terms.append((d,k,r,2**l-1))
  d+=l
 assert d==12
 return {key:prod(prob(k,r,(key[0]>>j)&mask,(key[1]>>j)&mask) for j,k,r,mask in terms) for key in hist}
if __name__=='__main__':
 hist=histories()
 old=avg('MMMM',[255]*4,hist)
 def cost(a):return sum(v*hist[k]for k,v in a.items())/sum(hist.values())
 oldcost=cost(old)
 data=json.loads(Path(__file__).with_name('patterns.json').read_text())
 def test(seq):
  new=avg(seq,[1445,2025,1445],hist)
  worse=[key for key in hist if new[key]>old[key]]
  worst=max(new[k]/old[k] for k in hist)
  return dict(sums=[total[k] for k in seq],bits=-log2(cost(new)/oldcost),price=float(cost(new)),worse=len(worse),patterns=len(hist),worst=float(worst),mass=float(F(sum(hist[k]for k in worse),sum(hist.values()))))
 rows=[test([types[n-8]for n in r['sums']]) for r in data]
 Path(__file__).with_name('physical.json').write_text(json.dumps(dict(old=float(oldcost),rows=rows),indent=1)+'\n')
 print('baseline',float(oldcost))
 for r in rows: print(r)
