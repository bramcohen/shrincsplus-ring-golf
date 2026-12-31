"""Integer pilots for W22 time cuts. Source blobs only, no Lean invocation."""
from itertools import product
from collections import Counter
import re
import subprocess

text = subprocess.check_output(["git", "show", "b8ee8499f:src/Alias29Alphabet.lean"], text=True)
for name,n,cap in [("second",255,6),("middle",1445,8),("last",2025,7)]:
    table = int(re.search("def "+name+r" : Nat := (0x[0-9a-fA-F]+)", text)[1],16)
    pts = Counter()
    for j in range(n):
        digits = [(table >> (16*j+4*k)) & 15 for k in range(4)]
        assert max(digits) <= cap
        pts.update(product(*[(d,cap+1) for d in digits]))
    assert sum(pts.values())==16*n and max(pts.values())<65536
    inner = sum(w<=cap for x,y,z,w in pts)
    print(name,len(pts),inner,round(inner/(len(pts)+inner),4))
    # Signed linear identity tested before toNat. Include both signs and zeros.
    for h in range(13):
        a=b=u=v=0
        for (x,y,z,w),c in pts.items():
            t=c*((x+y*h-z*w)%23-11)
            a+=(-t if w<=cap else t)
            b+=(t if w<=cap else 0)
            if w<=cap:
                u+=t
            else:
                v+=t
        assert (a,b)==(v-u,u)
def tri(a,b,t,l,r):
    return (a+t)*l+b*r if l>=r else a*l+(b+t)*r
for a,b,t,l,r in product(range(10),repeat=5):
    assert tri(a,b,t,l,r)==a*l+b*r+t*max(l,r)
# Every nonnegative weight tuple is covered by the two order cases on each branch.
for d,z,a,b in product(range(12),repeat=4):
    r=2**58
    m=(z*r+d)*b<=a*d*r
    assert not m or z*b<=a*d
    if not z and d:
        assert m==(b<=a*r)
points=[(c,h) for c in range(79) for h in range(79-c)]
print("cross",len(points),"head",sum(h<3 for c,h in points),"simple",sum(h>=3 and not(c<6 and c+h<=34) for c,h in points))
print("interior products",42648496*3,42648496*3/100000)
print("paired scalar steps",sum(q+1 for q in range(12,26))*6)
step=55749.16*33/32
base=[step*132028/844460,step*.375*1885129/4572309,step*.25*121539/376365]
paired=[step*65462/64080*77246/844460,step*.375*62480/62208*1324128/4572309,step*.25*89283/376365/2]
print("PB",base,"paired+PO",paired,"cuts",[round(x-y,3) for x,y in zip(base,paired)])

# Compare D16 end alignment against regular for every long length.
counts=[]
for length in range(9,37):
    n=2049-length
    groups=(n+319)//320
    stops=[((n-320*i+15)//16)*16 for i in range(groups-1,0,-1)]+[n]
    assert len(stops)==7
    for start,stop in zip([0]+stops,stops):
        assert start%16==0 and start<stop<=start+320
        assert all(start+16*((y-start)//16)==16*(y//16) for y in range(start,stop))
    counts.append(2*sum(stops))
print("aligned",min(counts),max(counts),56*(17536-max(counts))*180/29056)
print("G5 sensitivity", [(penalty,42648496*(3-penalty)*1e-5) for penalty in [0,1,2,3]])
