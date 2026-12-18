"""Remove the uniform initial-owner assumption from the two-helper experiment."""
from collections import Counter
from physical import *
def by_start():
 dp=[{(0,0):1} for _ in range(2049)]
 for depth in range(12):
  nxt=[]
  for d in range(2049):
   hist=defaultdict(int)
   for t,h in product(range(2),repeat=2):
    after=(2*d+h-t)%2049
    free=int((2*d+h-(1-t))%2049==0)
    send=int((2*d+t-h)%2049==0)
    for (x,y),n in dp[after].items():hist[2*x+free,2*y+send]+=n
   assert sum(hist.values())==4**(depth+1)
   nxt.append(hist)
  dp=nxt
 return dp
if __name__=='__main__':
 path=Path(__file__).resolve().parent
 starts=by_start()
 check=Counter()
 for h in starts:check.update(h)
 assert check==histories()
 def vector(seq,ranks):
  a=avg(seq,ranks,check)
  return [sum(a[k]*n for k,n in h.items()) for h in starts]
 old=vector('MMMM',[255]*4)
 results=[]
 for r in json.loads((path/'physical.json').read_text())['rows']:
  new=vector([types[n-8] for n in r['sums']],[1445,2025,1445])
  ratio=[x/y for x,y in zip(new,old)]
  assert abs(-log2(sum(new)/sum(old))-r['bits'])<1e-10
  z=dict(sums=r['sums'],uniformBits=r['bits'],worstBits=-log2(max(ratio)),worstStart=ratio.index(max(ratio)),sameOwnerBits=-log2(ratio[0]),losses=sum(x>1 for x in ratio))
  results.append(z)
  print(z,flush=True)
 (path/'entries.json').write_text(json.dumps(results,indent=1)+'\n')
