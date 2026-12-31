"""Check the paired-flag identity against the eight-mask reference."""
import sys
from math import perm
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from LateMoments2752 import families
for name,n,t,pts,center,tariff in families():
    for s in ([3,2,1] if name=="second" else [0]):
        R=1<<{3:448,2:448,1:512,0:576}[s]
        totals=[0,0]
        peak=0
        for pt in pts:
            p,q,a=tariff(pt,s,0,0,R,True,inputs=True)
            edges=[128*n*(16*n+x) if j>=s else 0 for j,x in enumerate(a)]
            e,f,g=[edges[j+1] if pt[j]<t else 0 for j in range(3)]
            u=4*(e+f+g)
            v=2*(e*f+e*g+f*g)
            z=e*f*g
            odd=sum(x<t for x in pt)%2
            powers=[1]
            alt=1
            lag=[]
            for d in range(29):
                if d:
                    powers.append(powers[-1]*p)
                    alt*=q
                def m(j):
                    return perm(d,j)*powers[d-j] if j<=d else 0
                plus=8*powers[d]+v*m(4)
                minus=u*m(2)+z*m(6)
                peak=max(peak,plus.bit_length(),minus.bit_length())
                delta=plus-minus
                first=2*(delta+8*(powers[d]+2*alt))
                second=0 if d<2 else edges[0]*d*(d-1)*lag[-2]
                lag.append(delta)
                for i,val in enumerate([first,second]):
                    expected=tariff(pt,s,i,d,R,True)
                    assert expected==(-val if odd else val),(name,pt,s,d,i)
                    totals[i]+=1
        print(name,s,*totals,peak,flush=True)
