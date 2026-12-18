"""Screen one 12-step replacement under the remaining verification budget."""
from route import *
from math import comb
from itertools import combinations_with_replacement
import json
types='abcdefghi'
for name,t in zip(types,range(8,17)):
 caps[name]=[8]*4
 total[name]=t
def sweep():
 # Fix the balanced rank conversion so each comparison has the same conversion cost.
 ranks=[1445,2025,1445]
 assert prod(ranks)==255**4
 results=[]
 for seq in combinations_with_replacement(types,3):
  v=2240-136+108+sum(total[k] for k in seq)
  if v*5024>4121*2755:continue
  result=[]
  for m in (1,2,3,4):
   a=b=[F(1)]
   for _ in range(4):b=mul(b,joint('M',255,m))
   for k,r in zip(seq,ranks):a=mul(a,joint(k,r,m))
   result.append([-log2(x/y) for x,y in zip(a,b)])
  results.append(dict(sums=[total[k]for k in seq],verify=v,gain=result))
 return results
if __name__=='__main__':
 results=sweep()
 for metric in [lambda a:a[0][0],lambda a:min(min(x)for x in a),lambda a:a[1][0],lambda a:min(a[0][:7]),lambda a:min(a[1][:7])]:
  r=max(results,key=lambda z:metric(z['gain']))
  print(r['sums'],r['verify'],[[round(x,4)for x in a[::3]]for a in r['gain'][:2]],min(r['gain'][0]))
 Path(__file__).with_name('sweep.json').write_text(json.dumps(results)+'\n')
