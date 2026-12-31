"""Invoke like NonceTimeRank2752.py from the same directory with the same four inputs."""
from pathlib import Path
import runpy
rank = runpy.run_path(str(Path(__file__).with_name("NonceTimeRank2752.py")))
manifest, signer, meas, groups, rows, median = (rank[k] for k in ("manifest","signer","meas","groups","rows","median"))
sizes={m:int(n) for role,m,h,n in map(str.split,manifest) if m in signer and role!="extra"}
base=30452.08+30610.545242-804.84-852.97-2600
def price(a,b,n=517):
    return base+sum(max(0,u-a)+max(0,s-b) for _,u,s in meas)+8431*(max(0,3.58-a)+max(0,6.4-b))+n*(a+b)
assert [median([x[i] for x in meas]) for i in range(3)]==[10.12,3.58,6.4]
for k in ["G9.8","G9.4","G9.7","G9.6","G8.3","four"]:
    obs=sorted((sizes[m] if k=="four" else int(rows[m]["size"]),m,x) for m,x in groups[k].items() if x)
    tiny=obs[:len(obs)//10]
    a,b=[median(x[i] for s,m,x in tiny) for i in [1,2]]
    print(k,len(tiny),a,b,price(a,b),price(a,b,783))
for a,b in [(2.97,6.48),(3,6.4),(3.58,6.4)]:
    print(a,b,price(a,b),price(a,b,783))
for n in [517,783]:
    for target in [72000,68400,72000-2848.862]:
        lo,hi=0.,3.58
        if price(hi,6.4,n)>target:
            print(n,target,"unreachable")
            continue
        for _ in range(45):
            mid=(lo+hi)/2
            if price(mid,6.4,n)<=target:hi=mid
            else:lo=mid
        print(n,target,hi,price(hi,6.4,n))

for n in (517,783):
    for i in (1,2):
        vals=sorted((x[i] for x in meas),reverse=True)
        charge=vals[int(n*len(vals)/10004)]
        minimum=sum(max(v-charge,0) for v in vals)*10004/len(vals)+charge*n
        print("resample",n,i,charge,minimum)
print("base",base)

for n in (517,783):
    for a,b in ((3,6.4),(3.58,6.4),(2.99,6.1)):
        print("empirical",n,a,b,base+sum(max(0,u-a)+max(0,s-b) for _,u,s in meas)*10004/1573+n*(a+b))
def best(n):
    s=base
    for i in (1,2):
        vals=sorted((x[i] for x in meas),reverse=True)
        q=vals[int(n*1573/10004)]
        s+=sum(max(0,v-q) for v in vals)*10004/1573+n*q
    return s
for limit in (72000,68400,69151.138):
    print("launch limit",limit,max(n for n in range(1001) if best(n)<=limit))
