"""Replay extraRef from the original recursive short chains, without group tables."""
from collections import defaultdict,Counter
from math import factorial,prod,perm
from hashlib import sha256
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from FrontInputs2752 import src,sparse

arcs=sorted((max(0,2*x-1)*2**(6-k),min(128,(2*x+1)*2**(6-k)),k,x)
            for k in range(6) for x in range(2**k+1))

def chains(path,prior,zero,gap):
    lo,hi,_,_=arcs[path[-1]] if path else (0,0,0,0)
    if gap+128-hi<=36:
        yield path,gap+128-hi
    if len(path)==5:return
    for j in range(path[-1]+1 if path else 0,69):
        l,h,k,_=arcs[j]
        if max(lo+1 if path else 0,prior)>=l+1 or hi>=h or (zero and k==0):continue
        yield from chains(path+(j,),hi+1 if path else 0,zero or k==0,gap+max(0,l-hi))

def mandatory(p,eta):
    ends=[(0,0)]+[arcs[j][:2] for j in p]+[(128,128)]
    vals=[]
    for k,cap in enumerate([289,405,637,1101,2029]):
        bits=0
        for (_,l),(u,_) in zip(ends,ends[1:]):
            if u<=l:continue
            length=(u-l)<<(k+4)
            v=((1<<length)-1)<<((l<<(k+4))%2049)
            mask=(1<<2049)-1
            bits|=mask if length>=2049 else (v&mask)|(v>>2049)
        w=1<<(k+2)
        vals.append((bits.bit_count()-cap+w-1)//w)
    return max(vals)-4*eta

def menus():
    bins=defaultdict(set)
    sets=entries=0
    for p,g in chains((),0,False,0):
        sets+=1
        if len(p)==3 and g==0:continue
        a=arcs[p[0]][2]+1 if arcs[p[0]][0]==0 else 0
        z=arcs[p[-1]][2]+1 if arcs[p[-1]][1]==128 else 0
        col=7*min([2]+[arcs[j][2] for j in p])+z
        fee=max(13,2**(a+1)-1)*max(7,2**z-1)
        item=len(p),g,mandatory(p,(a==0)+(z==0))
        eligible=[j for j in p if arcs[j][0]>0 and arcs[j][1]<128 and arcs[j][2]>=3]
        for i in range(len(eligible)+1):
            for erase in combinations(eligible,i):
                rest=tuple(j for j in p if j not in erase)
                ages=tuple(sorted(arcs[j][2] for j in erase))
                mult=factorial(i)//prod(factorial(ages.count(k)) for k in range(6))
                mult*=prod(2**(k+1)-1 for k in ages)
                bins[rest,ages,mult,col,fee].add(item)
                entries+=1
    print(sets,entries,len(bins),flush=True)
    return bins

@cache
def levels(r,i,m,g,c):
    out=[0]*(8-i)
    if 8*(29-m)<c:return out
    k,d,a,b=0,max(1,104*g),perm(r,m),2048**m
    while 8*k<c and m+k<29:
        x,y=(r-m-k)*12*g,2048*(c-8*k)
        if y*d<=x*max(d,(k+1)*1024):break
        k,a,b=k+1,a*x,b*y
    for l in range(k+1):
        v=((a<<224)+b-1)//b
        out[min(l,7-i)]=v
        x,y=(i+l+1)*(k-l)*1024,(l+1)*d
        if i+l>=7 and x<=y:break
        a,b=a*x,b*y
    return out

def main():
    assert __debug__
    bins=menus()
    totals=Counter()
    digest=sha256()
    for r in (30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66):
        E=Counter()
        for (_,ages,mult,col,fee),menu in bins.items():
            i=len(ages)
            best=map(max,zip(*(levels(r,i,*t) for t in menu)))
            for h,v in enumerate(best,i):
                E[i,h,col]+=v*fee*mult
        lit=sparse(src('ExtraR'+str(r)),'litE',21,8)
        for h in range(8):
            for c in range(21):
                total=sum((E[i,h,c]+91*26**i-1)//(91*26**i) for i in range(6))
                target=lit.get(c,{}).get(h,0)
                assert total<=target,(r,h,c,total,target)
                totals['same' if total==target else 'strict']+=1
                digest.update(total.to_bytes(40,'little'))
        levels.cache_clear()
    print(sorted(totals.items()),digest.hexdigest())

if __name__=='__main__':main()
