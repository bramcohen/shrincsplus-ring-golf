"""One aligned helper and one independent helper through 36 levels and the guard."""
from flare_compare import *
from mixedproof import transition,priceTable
@cache
def terminal(k,g):
 model.update(cap2=g[1],private=k==1,words=orig if g[-1]==-1 else labels(*g))
 terms=model['events']('flare' if k==2 else 'merged',True)
 mask=(1<<1020)-1
 ans=[0]*7
 for x,s in terms.items():
  m=1020-(x&mask).bit_count()
  for i in range(7):ans[i]+=s*m*(1020-((x>>(1020*i))&mask).bit_count())
 assert ans[1]==ans[2] if k==2 else True
 silent=sum(s*(1020-(x&mask).bit_count())*1020 for x,s in terms.items())
 return [ans[j] if j<=3 else ans[j+7-W] if j>=W-3 else silent for j in (4*d%W for d in range(W))]
@cache
def edges(key,r):
 p=priceTable(key,r)
 return [[(d,n*p[x,y]) for (d,x,y),n in row] for row in transition(4)]
def joint36(seq,k,g):
 v=terminal(k,g)
 for key,r in reversed(list(zip(seq,R*3))):
  v=[sum(n*v[d] for d,n in row)for row in edges(key,r)]
 return v
def outer():
 offers={}; mode=None
 for line in Path('outerflare.txt').read_text().splitlines():
  if line.startswith('A '):
   _,A,mode,*_=line.split()
   continue
  if line.strip() and line.split()[0].isdigit() and mode=='free':
   rem,n,_,*params=map(int,line.split())
   offers[int(A),rem]=n,params
 return offers
def run():
 ref=joint36(aac,0,(9,12,19,-1))
 print('A middle privateLevels (caps,sum) outerParameters verify slack | uniformBits worstBits sameBits')
 offers=outer()
 for A,name,seq in [(131,'AAC',aac),(131,'6cuts',((7,13),(7,12),(7,13))*3),(131,'high',((8,15),(7,13),(8,15))*3),(130,'AAC',aac),(129,'AAC',aac)]:
  fs,v,rs,seq=mid(seq)
  shift=sum((a[0]-b[0])*4*W for a,b in zip(seq,aac))
  for k in range(3):
   candidates=[(9,12,19,-1)]
   for a,b,c,t in [(9,12,19,19),(8,7,11,11),(5,4,5,7),(12,9,9,15),(9,10,12,15),(9,9,10,15),(8,8,8,12),(9,8,9,13),(10,10,11,15),(11,10,10,15),(10,7,8,12),(8,8,10,12),(10,11,13,16),(10,10,14,16),(12,10,13,17),(10,11,16,18),(12,11,16,17)]:
    candidates.append((a,b,c,t))
   best=None
   for g in candidates:
    a,b,c,t=g
    rem=2259-v+44-(a+b+(19 if t<0 else t)+4)
    if rem<0:continue
    n,pars=(45193,[435,396,435,396,108098,4002]) if A==131 else offers[A,min(rem,25)]
    slack=n-shift+512*146-1537*9-W*endcost(k,a,b,c)
    if slack<0:continue
    val=joint36(seq,k,g)
    bits=[log2(sum(ref)/sum(val)),-log2(max(x/y for x,y in zip(val,ref))),log2(ref[0]/val[0])]
    row=bits,g,pars,2259-rem+sum(pars[:4])-1662,slack
    if best is None or row>best:best=row
   if best:
    b,g,p,vf,s=best
    print(A,name,k,g,p,vf,s,'|',*[round(x,5)for x in b],flush=True)
if __name__=='__main__':run()
