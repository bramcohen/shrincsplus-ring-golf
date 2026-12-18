"""Combine independent low-load late terms. Usage: scratch output.csv [--pilot]."""
import csv,math,sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import deep_shapes as ds
from unified_small import g
from uniform2754_ordinary_history_budget import weight

ds.K=30;ds.B=300;ds.MASK=(1<<((ds.K+1)*ds.B))-1
ds.profile.cache_clear()
shape={t:ds.profile(min(46-t,11),False,0,0) for t in range(33,45)}
print('H11',shape[33][7:13])
x=Path(sys.argv[1])
prices={}
for r in csv.DictReader((x/'direct.csv').open()):
    key=tuple(int(r[k]) for k in ('width','q','t','m'))
    assert key not in prices
    prices[key]=float(r['full']),float(r['stop'])
L={}
for n in (3,5,8,12,16):
    L[n]={int(l):float.fromhex(a)for l,a in map(str.split,(x/f'length{n}').open())}
    assert len(L[n])==28
H=661779072;J=54*math.comb(32,4)
def revenue(u,q):
    w=float(weight(u,q))
    # independently charge all stages on each ordered invocation
    omission=w*1.0001e-57*(13*J+48*H)
    A={}
    f=x/f'prefix/unpruned_{u}_{q}'
    if not f.exists() or len(f.read_text().splitlines())!=40:
        if '--pilot'in sys.argv:return []
        raise ValueError(f)
    for l in f.open():
        a,b,t,*row=l.split(); t=int(t)
        assert len(row)==q+1 and (int(a),int(b))==(u,q)
        if t>=33:A[t]=[float(F(v))*g(u,t)**i*w for i,v in enumerate(row)]
    assert set(A)==set(range(33,41))
    out=[]
    for t in range(33,45):
        leaf=min(1.,2*q/(1<<min(11,46-t)))
        cap=(8 if t==33 else 6) if t<=36 else 10
        sums=[sum(prices[u,q,t,m][st]for m in range(3,min(q,cap)+1))for st in (0,1)]
        proj=gap=0.
        if t<=40:
            for m in range(cap+1,q+3):
                d=m-2 if t<=35 and m>=12 else m
                if d<=q:proj+=2*shape[t][m]*A[t][d]*leaf
            if t<=34:
                for l in range(1,ds.gap(q,t+11)+1):
                    gap+=2*leaf*min(v[l]*max(a*(1000/n)**i for i,a in enumerate(A[t])) for n,v in L.items())
        used=sums[int(t<=36)]+proj+gap+omission
        tick=1+math.ceil(used*1025*1024)
        out.append([u,q,t,*sums,proj,gap,omission,used,tick])
    return out

R=[r for q in range(3,29) for u in [16,32,64] for r in revenue(u,q)]
print('rows',len(R))
for t in [*range(33,45),0]:
    print(t,*[format(sum(r[i] for r in R if t==0 or t==r[2]),'.8g')for i in range(3,10)])
with open(sys.argv[2],'w')as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(('width','q','t','full','stop','projected','incomplete','omit','used','ticks'))
    w.writerows(R)
