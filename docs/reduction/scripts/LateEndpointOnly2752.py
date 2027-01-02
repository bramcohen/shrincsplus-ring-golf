"""Physical padding with no Direct endpoints below load seven."""
import contextlib
import io
import runpy
from fractions import Fraction as F
from math import ceil
from pathlib import Path

with contextlib.redirect_stdout(io.StringIO()):
    model=runpy.run_path(str(Path(__file__).with_name("LateWholePad2752.py")))
W,Y,T=(model[k] for k in ("W","Y","T"))
# Sum Git blob sizes at 696ed294df50 for LateDirect{Frames,Charges,Dates,Ready,State}q.
sizes=[0]*7+[37003,45396,48181,50588,59716,61672,64053,78012,81075,
             85054,87217,90142,93137,95867,98358,101552,105779,
             109769,112969,122595,127527,130504]
front={2:[(384789314,0,())]}
for m in range(7,29):
    opts=[]
    charge=0
    for n in range(m,2,-1):
        charge+=sum(ceil(Y[u,m]*W[u,n]/W[u,m]*F(512,511)**(m-n))
                    for u in (16,32,64))
        opts.extend((price+charge,size+sizes[m],path+(m,))
                    for price,size,path in front.get(n-1,()) if price+charge<=1560*T)
    keep=[]
    for p,s,cuts in sorted(opts):
        if not keep or s<keep[-1][1]:
            keep.append((p,s,cuts))
    front[m]=keep

for D,Fcap in [(624509691,1136),(624509691,1250),(609093949,1250),(518498808,1250)]:
    cap=5584610697-D-T*(Fcap+F(4271,2))
    if Fcap==1136:
        cap=min(cap,1440*T)
    p,s,cuts=min((x for x in front[28] if x[0]<=cap),key=lambda x:x[1])
    print(D,Fcap,p,sum(sizes)-s,cuts,int(cap-p))

# With the column exchange and RS-10b, keep all original S1b loads.
for sweep in (5284316, 20700058):
    D=518498808-5284316+sweep
    cap=5584610697-D-T*(1136+F(4271,2))
    p,s,cuts=min((x for x in front[28] if x[0]<=cap),key=lambda x:x[1])
    print('keep S1b',D,p,sum(sizes)-s,cuts,int(cap-p))
