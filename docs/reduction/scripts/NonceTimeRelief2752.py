import hashlib,sys
from pathlib import Path
from collections import Counter
p=Path(sys.argv[1])
assert hashlib.sha256(p.read_bytes()).hexdigest()=="fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce"
assert hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest()=="db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf"
seeds={m for m,*ds in map(str.split,Path(sys.argv[2]).read_text().splitlines()) if "Mathlib" in ds}
mem={};A={};hot={};names={}
for line in p.read_text().splitlines():
    k,_,_,r,_,deps,ms=line.split("\t")
    assert set(deps.split())<=A.keys()
    mem[k]=int(r);names[k]=ms.split()
    A[k]=set(deps.split()).union(*(A[j] for j in deps.split()))
    hot[k]=bool(seeds&set(ms.split())) or any(hot[j] for j in deps.split())
def threshold(i,j):
    if i==j or j in A[i] or i in A[j]:return None
    missing=max(0,mem[i]+mem[j]-20*2**30)
    count=int(hot[i])+int(hot[j])
    return (missing+count-1)//count if count else (0 if missing==0 else None)
need={k:sorted((v,j) for j in mem if (v:=threshold(k,j)) is not None) for k in mem}
six=['B'+str(i) for i in (176,198,203,228,230,231)]
for i in six:print(i,names[i][0],mem[i],hot[i],need[i][:1])
print("cold",[k for k in mem if not hot[k]])

for delta in [507656192,826611712,1024549648,1920997376,2380351488,2734972928,3120703488]:
    print(delta,[sum(q<=delta for q,j in need[i]) for i in six])
from decimal import Decimal as D
forced=dict(zip(six,map(D,"69.46 686.57 555.38 1809.30 1357.64 1457.52".split())))
assert sum(forced.values())==D("5935.87")
for effective in [D(0),D(".53")]:
    for premium in [D(0),D("1103.107256")]:
        total=D("60640.995204")+D("9.4")*670-effective*sum(hot.values())+premium
        for delta in sorted({0}|{need[k][0][0] for k in six}):
            idle=sum(forced[k]-effective for k in six if need[k][0][0]>delta)
            if total+idle<72000:
                print(effective,premium,total,delta,(72000-total-idle)/2)
                break
