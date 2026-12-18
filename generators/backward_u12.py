"""Upper counts of joint deep or immediate repairs, not including direct assistance."""
from functools import cache
from collections import defaultdict,Counter
from math import comb,perm,fsum
from itertools import product
import csv
W=2049
MAX=28
B=224
LOW=(1<<B)-1
MASK=(1<<(B*(MAX+1)))-1
assert comb(1100,MAX)<1<<B

def unpack(p):
    return tuple((p>>(B*j))&LOW for j in range(MAX+1))

@cache
def arcs(seq):
    # Side oriented outside -> target. The sibling cone at r has 2^(46-r) leaves.
    assert tuple(sorted(set(seq)))==seq and min(seq)>=37 and max(seq)<=44
    y=0
    roles={}
    for r in seq:
        width=1<<(46-r)
        assert y%width==0
        for j in range(r,46):
            half=1<<(45-j)
            for x in range(y,y+width+1,2*half):
                a,b=max(y,x-half),min(y+width,x+half)
                if (j,x) in roles:
                    a0,b0=roles[j,x]
                    assert b0==a
                    a=a0
                roles[j,x]=a,b
        y+=width
    assert len(roles)<=1100
    return y,tuple(sorted(roles.values()))

@cache
def count(seq):
    # Packed coefficients. State is previous end and current end.
    n,events=arcs(seq)
    by=defaultdict(dict)
    for a,b in events:
        if a==0:by[b][0]=by[b].get(0,0)+(1<<B)
    for r in sorted({b for _,b in events}):
        row=by.pop(r,{})
        if r==n:return sum(row.values())
        if not row:continue
        left=iter(sorted(row.items()))
        l,v=next(left,(n,0));s=0
        for a,b in events:
            if a>r:break
            if b<=r:continue
            while l<a:
                s+=v
                l,v=next(left,(n,0))
            if s:by[b][r]=by[b].get(r,0)+((s<<B)&MASK)
    raise AssertionError

@cache
def side(word,required):
    groups=[]
    for i in word:
        if required>>i&1:
            if not groups:groups=[[]]
            groups[-1].append(37+i)
        elif groups and groups[-1]:groups.append([])
    p=1
    for g in groups:
        if g:p=(p*count(tuple(g)))&MASK
    return p

def coeff(t,d):
    return (side(tuple(i for i in range(8) if (t>>i&1)),d)*side(tuple(i for i in range(8) if not (t>>i&1)),d))&MASK

@cache
def avg(d):
    return unpack(sum(coeff(t,d) for t in range(256)))

def repair(d,q,rate=1/2048):
    return fsum(c*perm(q,k)*rate**k for k,c in enumerate(avg(d)) if c and k<=q)/256

def verify():
    for r in range(37,45):
        x=unpack(count((r,)))
        assert x[:3]==(0,0,1)
    for seq in ((44,),(43,),(43,44)):
        n,ev=arcs(seq)
        c=[0]*(MAX+1)
        for choices in product((0,1),repeat=len(ev)):
            coverage=[0]*n
            for (a,b),present in zip(ev,choices):
                if present:
                    for j in range(a,b):coverage[j]+=1
            if min(coverage)>0 and all(not present or min(coverage[a:b])==1 for present,(a,b) in zip(choices,ev)):
                c[sum(choices)]+=1
        assert unpack(count(seq))==tuple(c)
    # One path cannot meet two distinct markers in the common window.
    for i in range(1,10):
        A=set(range(1024,1025+(1<<i)))
        for j in range(i+1,10):
            A={(2*x+b)%W for x in A for b in (0,1)}
            assert not A.intersection(range(1024,1025+(1<<j)))
    assert avg(0)[0]==256
    for d in range(1,256):
        assert not any(avg(d)[:1+d.bit_count()])
        assert coeff(255,d)==coeff(0,d)
if __name__=='__main__':
    verify()
    with open('backward_u12_counts.csv','w') as f:
        w=csv.writer(f)
        w.writerow(['mask','digits',*map(str,range(MAX+1))])
        for d in range(256):w.writerow([d,d.bit_count(),*avg(d)])
    print('Unconditional choices, q=22')
    for m in range(1,9):
        a=[repair(d,22) for d in range(256) if d.bit_count()==m]
        print(m,min(a),sum(a)/len(a),max(a))
