import sys,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from statistics import median
data=Path(sys.argv[1]).read_bytes()
print(hashlib.sha256(data).hexdigest())
rs=[(m,j,int(n),int(h),int(u),int(s),int(r),int(a)) for m,j,n,h,u,s,r,a in map(str.split,data.decode().splitlines()) if r!="-"]
print(Counter(r[3] for r in rs))
def stats(xs):
    return [len(xs),len(set(x[0] for x in xs))]+[median(row) for row in zip(*[x[4:7]+(x[4]+x[5],) for x in xs])]
for cap in (2048,4096,8192):
    for main in (0,1):
        sub=[r for r in rs if r[2]<=cap and r[7]>=main and r[3]!=1]
        print(cap,main,*[stats([r for r in sub if r[3]==i]) for i in (0,2)])
        for width in (8192,1024):
            groups=defaultdict(lambda:[[],[]])
            for r in sub:groups[r[1],(r[2]-1)//width][r[3]//2].append(r)
            pairs=[[y-x for x,y in zip(stats(a)[2:],stats(b)[2:])] for a,b in groups.values() if a and b]
            if pairs:print(width,len(pairs),list(map(median,zip(*pairs))))
for phase in (False,True):
    rows=[r for r in rs if (r[1].removeprefix("P-")[:15]>="20261229T210000")==phase]
    print("phase",phase)
    for i in (0,1,2):print(i,stats([r for r in rows if r[3]==i and r[2]<=4096]))
print("latest no",sorted(set(r[1] for r in rs if r[3]==0))[-4:])
for lim in (512,1024,2048,4096):
    for i in (0,2):
        rows=[r for r in rs if r[1].removeprefix("P-")[:15]>="20261229T210000" and r[2]<=lim and r[3]==i]
        print(lim,i,len(set(x[1] for x in rows)),stats(rows))
