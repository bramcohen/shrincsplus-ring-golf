"""All detailed row pages. Keys are shape, followers, role and total activations."""
from packing import layout
from collections import defaultdict
from pathlib import Path
import sys
rows=defaultdict(dict)
for line in open(sys.argv[1]):
 r,k,t,l,a,b,m,f,*v=map(int,line.split())
 if r%8 not in (0,1,2,5,6) or t+l>4 or (r%8!=0 and l!=1):continue
 assert f+sum(v)==2048*m and max(v+[f])<2**160
 assert a+b<=k+t+l and (a,b) not in rows[r//8,k,r%8,t+l]
 rows[r//8,k,r%8,t+l][a,b]=sum(z<<(160*i) for i,z in enumerate([f,*v]))
ns='Uniform2754.ChainCompact.Page'
def name(j):return 'Uniform2754ChainCompactRows'+str(j)
for s in [4,5,0,1,2,3]:
 text=f'''import Uniform2754ChainCompactEndLayout
import Uniform2754ChainCompactEndGrid
namespace {ns}.Rows{s}
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 200000
def blob : ℕ → ℕ → ℕ → ℕ
'''
 count=0
 for (j,k,r,m),data in sorted(rows.items()):
    if j!=s:continue
    words=[data.get((a,b),0) for a in range(k+m+1) for b in range(k+m+1-a)]
    descriptor,payload=layout(words)
    text+=f"  | {k},{r},{m} => End.expand {k+m} ⟨{int.from_bytes(descriptor,'little'):#x}, {int.from_bytes(payload,'little'):#x}⟩\n"
    count+=1
 text+=f'''  | _,_,_ => 0
def matrix (k r m : ℕ) := End.matrix (k+m) (blob k r m)
end {ns}.Rows{s}
'''
 Path(name(s)+'.lean').write_text(text)
 print(s,count,len(text.encode()))
