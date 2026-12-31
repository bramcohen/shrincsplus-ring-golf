"""Exact changes to the mixed area cap from changing only block size."""
import sys
from pathlib import Path
from hashlib import sha256
from itertools import accumulate
from functools import cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
import D1Schedule2752 as s
from AreaSweepSuffix2752 import counts
import subprocess
from fractions import Fraction as F
sg=s.sg

@cache
def cost(L,D):
    n=2049-L
    return sum(sum(pre[min(y+D,n)] for y in range(0,n,D))*2
               for g in (L-1,L)
               for pre in [[0]+list(accumulate(10+3*r for _,r,_ in counts(g)))])

def bill(L,den,D,emit=None):
    h,b,p=s.schedule(L)
    I,E=sg.nodeTables(b,p,F(1,den),h,16384)
    P=dict(s.template(L),L=L+D-1,h=h,p=p,I=I,E=E,D=D)
    if D!=s.block(L):
        P.update(work=85,w=85+10+P['shift'])
    s.guards(dict(P,S=1,D=1) if D>16 else P)
    bits,work,shift=(P[k] for k in ("bits","work","shift"))
    rows=[f"{L} {D} {bits} {work} {shift}"]
    for j in range(11):
        rows.append(" ".join(str(sg.units(P,0,j,d)) for d in range(2049)))
    for e in range(2048):
        j,x=sg.decode(e)
        a,c=sg.base(j,x,p)
        rows.append(f"{j} {sg.start(e)} {sg.upw(a<<shift,c)} {sg.upw(a<<shift,c*16384)}")
    run=subprocess.run([sys.argv[1]],capture_output=True,check=True,input="\n".join(rows)+"\n",text=True)
    n=2049-L
    l,r=[list(map(int,line.split())) for line in run.stdout.splitlines()]
    assert len(l)==len(r)==2048
    if emit is not None:
        emit(l[:n],r[:n])
    return int(run.stderr),sum(x*y for x,y in zip(l[:n],reversed(r[:n]),strict=True))

def main():
    assert __debug__
    digest=sha256()
    for lane in s.lanes():
        L=lane['L']
        den=lane['x'][1]
        D=s.block(L)
        _,ref=bill(L,den,D)
        digest.update(f"{L} {lane['tag']} {ref}\n".encode())
        for d in ((3,4,5,6,8) if L<=8 else (10,12,14,16) if L<=16 else ()):
            bits,v=bill(L,den,d)
            print(L,den,d,ref,v,float(F(v,ref)),cost(L,D)-cost(L,d),bits,flush=True)
    assert digest.hexdigest()=="a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1"
    print(digest.hexdigest())
if __name__=="__main__":
    main()
