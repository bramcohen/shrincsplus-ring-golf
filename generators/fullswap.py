"""Screen three identical 12-step replacements. Only a restricted route test."""
from entries import *
from time import monotonic
R=(1445,2025,1445)
assert prod(R)==255**4
keys=[(c,t) for c in (7,8) for t in range(8,17)]
for key in keys:
 caps[key]=[key[0]]*4;total[key]=key[1]
@cache
def fast(k,r):
 w=words(k);wt=weights if k=='M' else [(i+1)*r//len(w)-i*r//len(w) for i in range(len(w))]
 d=len(caps[k]);sh=1<<d
 tab=[[0]*sh for _ in w]
 for subset in range(sh):
  ids=[j for j in range(d) if subset>>j&1]
  # Sparse exact cumulative table over helper values.
  sums=defaultdict(int)
  for x,n in zip(w,wt):
   sums[tuple(x[j]for j in ids)]+=n
  for a in range(len(ids)):
   for y in sorted(product(*(range(caps[k][j]+1) for j in ids))):
    if y[a]:sums[y]+=sums[y[:a]+(y[a]-1,)+y[a+1:]]
  for row,x in zip(tab,w):row[subset]=sums[tuple(x[j]-1 for j in ids)]
 out=[]
 for m in range(1,5):
  x=[sum(n*a[i]**m for n,a in zip(wt,tab))*(-1)**i.bit_count() for i in range(sh)]
  for j in range(d):
   for i in range(sh):
    if i>>j&1:x[i]+=x[i^(1<<j)]
  row=[0]*(d+1)
  for i,v in enumerate(x):row[d-i.bit_count()]+=v
  out.append(row)
 assert out[0][0]==collision(k,r)*r*r
 return out
@cache
def budget(cs):
 seq=list('AB')+[(c,8) for c in cs]*3
 fs=tuple(cost(u,seq)for u in U)
 return fs,price(fs)
def powers(seq,ranks,m):
 x=[1]
 for k,r in zip(seq,ranks):x=mul(x,fast(k,r)[m-1])
 return x
def run():
 tic=monotonic()
 ref=[powers('MMMM',[255]*4,m)for m in range(1,5)]
 for m in range(1,5):
  assert [F(v,255**(m+1)) for v in fast('M',255)[m-1]]==joint('M',255,m)
 opts=[];tested=0
 for seq in product(keys,repeat=3):
  v=2240-3*136+3*sum(4*(c+1)+t for c,t in seq)
  if v*5024>4121*2755: continue
  fs,slack=budget(tuple(c for c,t in seq))
  if slack<0:continue
  tested+=1;gains=[];loss=[]
  for m in range(1,5):
   y=powers(seq,R,m);x=ref[m-1]
   loss.append(min(-log2(a/b)for a,b in zip(y[:-1],x[:-1])))
   gains.append(-log2(y[0]/x[0]))
  if len(gains)==4:opts.append(dict(minDrop=loss,seq=seq,verify=v,slack=slack,cost=fs,noDrops=gains))
 opts.sort(key=lambda z:-min(z['minDrop']))
 print(tested,len(opts),opts[:1],max(opts,key=lambda z:z['noDrops'][0]),monotonic()-tic,flush=True)
 starts=by_start();hist=Counter()
 for h in starts:hist.update(h)
 unique=list({tuple(sorted(h.items())) for h in starts})
 idx={h:i for i,h in enumerate(unique)};which=[idx[tuple(sorted(h.items()))]for h in starts]
 counts=Counter(which)
 print('patterns',len(hist),'starts',len(unique),flush=True)
 @cache
 def col(k,r,x,y):
  sums,wt=rank(k,r)
  if not y:return r*sum(n*a[((1<<len(caps[k]))-1)^x]for n,a in zip(wt,sums))
  return int(prob(k,r,x,y)*r**3)
 def vec(seq,rs):
  d=0;terms={h:1 for h in hist}
  for k,r in zip(seq,rs):
   z=(1<<len(caps[k]))-1
   for x,y in hist:terms[x,y]*=col(k,r,x>>d&z,y>>d&z)
   d+=len(caps[k])
  return [sum(terms[h]*n for h,n in a)for a in unique]
 old=vec('MMMM',[255]*4)
 for j,row in enumerate(opts):
  new=vec(row['seq'],R)
  ratio=[x/y for x,y in zip(new,old)]
  cost=lambda v:sum(v[i]*n for i,n in counts.items())
  row.update(uniformBits=-log2(cost(new)/cost(old)),worstBits=-log2(max(ratio)),
    worstStart=which.index(ratio.index(max(ratio))),sameOwnerBits=-log2(ratio[which[0]]),
    losses=sum(n for i,n in counts.items() if new[i]>old[i]))
  if j%50==0:print(j,monotonic()-tic,flush=True)
 opts.sort(key=lambda r:-r['worstBits'])
 print(opts[:2],monotonic()-tic)
 Path(__file__).with_suffix('.json').write_text(json.dumps(dict(tested=tested,results=opts),indent=1)+'\n')
if __name__=='__main__':run()
