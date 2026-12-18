"""Diagnostic charge with up to two unpriced alias marks. Input from OpenScan.cpp."""
import sys,csv,math
from pathlib import Path
from fractions import Fraction as F
from deep_shapes import gap
from unified_small import g
from Uniform2754ChainRimPostLagLateDirect import weight
x=Path(sys.argv[1])
counts={}
for row in Path(sys.argv[2]).read_text().splitlines():
    z,a,b,c,d=row.split()
    counts[int(z),int(a),int(b),int(c)]=float(d)
assert len(counts)==4*28*3*29
writer=csv.writer(sys.stdout)
writer.writerow('width q t gap distinct one two'.split())
for u in (16,32,64):
    for q in range(3,29):
        f=x/f'prefix/unpruned_{u}_{q}'
        w=float(weight(u,q))
        for row in f.read_text().splitlines():
            a,b,t,*v=row.split()
            t=int(t)
            if t not in (33,34):continue
            assert (int(a),int(b),len(v))==(u,q,q+1)
            A=[float(F(r))*g(u,t)**i*w for i,r in enumerate(v)]
            factor=2*min(1,2*q/2048)
            for l in range(1,gap(q,t+11)+1):
                def val(z):
                    B=[sum(A[i+r]*math.comb(3*l+2,r)*z**r for r in range(min(q-i,3*l+2)+1))/(1+z)**(l+1) for i in range(q+1)]
                    return [factor*sum(B[i]*counts[z,l,h,i] for i in range(q+1)) for h in range(3)]
                writer.writerow([u,q,t,l,*min((val(z) for z in (1,4,12,32)),key=sum)])
