"""Finite support count for merged guard and first-row exception. Integer bounds."""
import json,itertools
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from math import comb,ceil,log2
from functools import cache
here=Path(__file__).resolve().parent
c=json.loads((here/'UniformSum.json').read_text())
def labels(caps,t,w):
    words=[a for a in itertools.product(*(range(v+1)for v in caps)) if sum(a)==t]
    return [(a,n)for a,n in zip(words,w,strict=True)if n]
top=sum(n for a,n in labels(*c['top'])if a[0]==0)
assert top==87
(a,b,d,t),weights=c['guard']
words=labels((a,b,d),t,weights)
# Distinct offsets s=4*(history owner - target owner) mod 2049, signed.
# R is first sibling, S second sibling, T guard. X,Y can reconstruct R.
W=2049
def guard():
    counts=Counter()
    for i in range(4):
        R=1-i//2
        done=Counter()
        for off in range(-3,4):
            for h in range(4):
                m=(off*pow(2,-1,W)+h//2)%W
                x=(off*pow(2,-1,W)+1-h//2)%W
                v,z=(off+h)%W,(off+(h^1))%W
                ext=8*(2*R in (v,z))+16*(2*R+1 in (v,z))
                for (u,e,g),n in words:
                    A=99 if m==R else u if x==R else -1
                    B=99 if v==i^1 else e if z==i^1 else -1
                    C=g if v==i else 0 if z==i and e==b else -1
                    done[A,B,C,ext]+=n
        for (r,s,t),n in words:
            hist=Counter()
            for (A,B,C,ext),w in done.items():
                hist[(A>=r)+2*(B>=s)+4*(C>=t)+ext]+=w
            # success is S and T and (R or (X and Y))
            for mask in range(32):
                if bool(mask&1)!=bool(mask&24):continue
                hit=sum(w for m,w in hist.items() if m&mask)
                counts[hit]+=n*(-1)**(mask.bit_count()+bool(mask&24))
    return counts
terms=guard()
@cache
def guard_bound(q,header=14):
    # Conditional on all header paths, each suffix has 44-header independent bits.
    N=2**(44-header)
    p=F((N+W-1)//W,N)
    assert p*7<1
    # Dominate each relevant offset by p. Surplus comes from silent offset.
    return sum(w*(1-p*h/1020)**q for h,w in terms.items())/1020
for q in [1,15,26,27,28,30,40,64,100]:
    g=guard_bound(q)
    print('q',q,'guard',float(g),'relative to old 31/255/3400 after 87/255',float(g*3400*87/31))
def old(q):
    r=F(9,4096)
    return F(31,255)*(F(49,20000)*q*r+F(3,80)*q*(q-1)*r*r)
for h in [20]:
    worst,q=max((F(top,255)*guard_bound(q,h)/old(q),q)for q in range(29,101))
    print('high header',h,'worst ratio',float(worst),'at',q)
import re,ast,csv
from math import factorial
root=here.parent
text=(root/'rootmoment/WeakExactBands.lean').read_text()
def tables(name):
    out={}
    for row in text.split('def '+name+' ')[1].split('def ')[0].splitlines():
        if 'if n=' not in row:continue
        n=int(re.search('n=([0-9]+)',row)[1])
        v=[int(s) for s in re.findall('(?:then|else) ([0-9]+)',row)]
        out[n]=v+[v[-1]]*(3-len(v))
    return out
bits,units=tables('bits'),tables('units')
assert len(bits)==31 and len(units)==10
def raw(k,m):return units[m][k]*2**140 if m in units else 2**(200-bits[m][k])
def tile(k,n):
    m=min(i for i in bits if i>=n)
    return raw(k,m)*16**(m-n)//15**(m-n)+1
rows=[(name,2**40+int(cap),ast.literal_eval(ex))for name,cap,ex in re.findall(
    r'namespace ([G-O])\s+abbrev inputs.*?cap := (\d+)\s+exps := (\[.*?\])',
    (root/'J9Data92.lean').read_text(),re.S)]
assert len(rows)==9
Z=2**18*4992*2160
Zm=Z-36*614407-512*36*82-512*4992*6*2
a=F(2**81*39*135*255**15*(2**62//255**6)*4002,2**129)
def factor(k,m):
    if m<=40 and k==0:return F(1)
    return F(top,255)*guard_bound(m,20)/old(m)
with (here/'game_endpoint.csv').open('w')as f:
    w=csv.writer(f)
    w.writerow(['width','load','old_conditional_bits','new_guard_factor','conditional_projected_bits'])
    for k in range(3):
        for m in bits:
            base=F(raw(k,m),2**200)
            w.writerow([16<<k,m,-log2(base),float(factor(k,m)),-log2(base*factor(k,m))])
with (here/'game_window.csv').open('w')as f:
    w=csv.writer(f)
    w.writerow(['window','old1to28','new1to28','old29to100','new29to100','tail101','combined','times251over250','against223000'])
    for name,ld,ex in rows:
        tail=a*F((ld*36)**101,factorial(101)*Zm**101)
        lo=hi=prior_lo=prior_hi=0
        for k,(s,num) in enumerate([(25,960*312),(30,960*100+32*312),(36,3200)]):
            sh=F(num*2**18*s,Zm)*a
            for n in range(1,101):
                def wt(power):
                    return max(ceil(F((ld*s)**n*ex[3*k+y][1],factorial(n)*Y**n*2**(160-power)))for y,Y in enumerate([Z,Zm]))
                if n<=28:
                    if n<=[28,26,14][k]: continue
                    tilt=max(F(factorial(n),factorial(n-j)*8**j)for j in range(n+1))
                    cost=sh*F(wt(120),2**120)*tilt/2**[0,180,126][k]
                    prior_lo+=cost*F(31,255*3400)
                    lo+=cost*F(top,255)*guard_bound(n,14)
                else:
                    price=sh*F(wt(160)*tile(k,n),2**360)
                    prior_hi+=price
                    hi+=price*factor(k,min(i for i in bits if i>=n))
        assert prior_lo<=F(79536,10**12) and prior_hi+tail<=F(100000,10**12)
        combined=lo+hi+tail
        over=combined*F(251,250)
        line=[name]+[float(x*10**12)for x in (prior_lo,lo,prior_hi,hi,tail,combined,over,F(223000,10**12)-over)]
        w.writerow(line)
        print('window',name,*[round(x,4)for x in line[1:]])
