"""Read InteriorPool2752.py --bills output and propose the scaled ticket shares."""
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
import sys

text=Path(sys.argv[1]).read_bytes()
audit=[]
bills=defaultdict(dict)
checks={}
cases=0
for line in text.decode().splitlines():
    r=line.split()
    if r[0]=='group':
        u,q,e,v,n=map(int,r[1:6])
        assert 0<=v<e<=q<=28 and v<=12 and n>0
        x=int(r[7])
        assert x>=0 and (e,v) not in bills[q,u]
        bills[q,u][e,v]=x
        cases+=n
        r=r[:7]
    elif r[0]=='pair':
        q,u,n,px,py,limit,x,B,a,b=map(int,r[1:])
        assert x==sum(bills[q,u].values()) and a>0 and b>0
        assert (a*x+b-1)//b==px<=py<=limit
        assert B==limit*b//a and B>=x
        checks[q,u]=B
        r=r[:7]
    audit.append(' '.join(r))
assert sha256(('\n'.join(audit)+'\n').encode()).hexdigest()=='ad9fff8e7c42fa8a36a4081cf5b3e130b6e33e2d8ef52327f88f2283d1f201d4'
assert len(checks)==len(bills)==75 and cases==9704

def pack(ns,w):
    assert all(0<=x<2**w for x in ns)
    return sum(x<<(w*i) for i,x in enumerate(ns))

rows=[]
offsets=[0]
slack=[]
for key,G in sorted(bills.items()):
    q,u=key
    assert len(offsets)-1==3*(q-4)+{16:0,32:1,64:2}[u]
    B=checks[key]
    assert B>0
    A={g:((x<<17)+B-1)//B for g,x in G.items()}
    T=sum(A.values())
    for (e,v),share in sorted(A.items()):
        grant=B*share//T if T else 0
        assert grant>=G[e,v]
        slack.append(grant-G[e,v])
        rows.append((share<<9)+32*v+e)
    offsets.append(len(rows))
assert len(rows)==631
index=pack(offsets,10)
word=pack(rows,26)
for i,G in enumerate(v for k,v in sorted(bills.items())):
    lo=(index>>(10*i))%1024
    hi=(index>>(10*i+10))%1024
    raw=[(word>>(26*j))%2**26 for j in range(lo,hi)]
    back={(r%32,r//32%16):r//512 for r in raw}
    assert len(raw)==len(G) and back.keys()==G.keys()
    B=checks[sorted(bills)[i]]
    T=sum(back.values())
    assert all(x<=(B*back[g]//T if T else 0) for g,x in G.items())
    assert sum(B*a//T if T else 0 for a in back.values())<=B

ns='Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History'
source=f'''import Std
namespace {ns}

def shareIndex (i : Nat) := ({hex(index)} >>> (10*i)) % 1024

def shareWord : Nat := {hex(word)}

def proposedShares (k : Fin 3) (q : Nat) (g : Nat × Nat) : Nat :=
  let i := 3*(q-4)+k.val
  let start := shareIndex i
  let row := shareWord >>> (26*start)
  let tag := 32*g.2+g.1
  let found := (List.range (shareIndex (i+1)-start)).find? fun j =>
    (row >>> (26*j)) % 512 == tag
  match found with
  | none => 0
  | some j => (row >>> (26*j+9)) % 131072

end {ns}
'''.encode()
print(len(checks),len(rows),cases,min(slack),sum(v==0 for v in slack))
print(sha256(text).hexdigest(),len(source),sha256(source).hexdigest())
if len(sys.argv)==3:
    with open(sys.argv[2],'xb') as f:
        f.write(source)
