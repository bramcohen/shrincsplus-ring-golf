"""Check all short-set deletions by two packed reads and an exact key comparison."""
from ast import literal_eval
from pathlib import Path
from collections import Counter
from math import factorial,prod
from itertools import combinations
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from LowBillKernelPilot2752 import A,src,generate
from ShortStreams2752 import canon
from FrontHistogram2752 import tables,hist,leaves,src as main_src

def readtree(s):
    tok=iter(re.findall(r'if n < (\d+) then|(\[\(.*?\)\])(?= else|\s*$)',s))
    out=[]
    def walk():
        a,b=next(tok)
        if a:
            walk()
            assert len(out)==64*int(a)
            walk()
        else:out.extend(literal_eval(b))
    walk()
    assert not list(tok)
    return out

def fee(p):
    a=A[p[0]][2]+1 if p and A[p[0]][0]==0 else 0
    b=A[p[-1]][2]+1 if p and A[p[-1]][1]==128 else 0
    return max(13,2**(a+1)-1)*max(7,2**b-1)
def mult(t):
    return factorial(len(t))//prod(factorial(t.count(i)) for i in range(6))*prod(2**(i+1)-1 for i in t)

def code(p,t):
    a=sum((j+1)<<(7*i) for i,j in enumerate(p))
    b=sum(t.count(i)<<(3*(i-3)) for i in (3,4,5))
    assert len(p)<=5 and max(p,default=0)<69 and t==sorted(t) and all(3<=j<=5 for j in t) and len(t)<=5
    return (a<<9)+b

def decode(z):
    return ([a-1 for i in range(5) if (a:=(z>>(9+7*i))&127)],
            [3+i for i in range(3) for _ in range((z>>(3*i))&7)])

def build(data,tags):
    def pages(xs,w):
        packed=[]
        for start in range(0,len(xs),64):
            row=xs[start:start+64]
            assert all(0<=x<1<<w for x in row)
            raw=sum(x<<(w*i) for i,x in enumerate(row))
            tag=len(tags)+1
            assert tag<4096
            tags.append(raw)
            packed.append((raw<<12)+tag)
        def read(i):
            assert 0<=i<len(xs)
            return (packed[i//64]>>(12+w*(i%64)))&((1<<w)-1)
        assert all(read(i)==x for i,x in enumerate(xs))
        return read,sum(len(hex(c))+2 for c in packed)

    for trial in range(256):
        m=len(data)*5//4+1+trial
        b=len(data)//3+1+trial
        groups=[[] for _ in range(b)]
        for z in data:groups[z%b].append(z)
        if any(len({z//b%m for z in row})!=len(row) for row in groups):continue
        out=[0]*m
        disp=[0]*b
        for i in sorted(range(b),key=lambda k:-len(groups[k])):
            row=groups[i]
            for off in range(m):
                if all(not out[(z//b+off)%m] for z in row):
                    disp[i]=off
                    for z in row:out[(z//b+off)%m]=(z<<14)+data[z]+1
                    break
            else:break
        else:
            d,a=pages(disp,17)
            r,c=pages(out,58)
            assert all(r((z//b+d(z%b))%m)==(z<<14)+v+1 for z,v in data.items())
            return a+c,lambda z:r((z//b+d(z%b))%m),out
    raise ValueError(len(data))

def main():
    assert __debug__
    book=src("ColGroups")
    prof=list(map(canon,readtree(book.split('def profC (')[1].split('noncomputable def profOf')[0])))
    groups=readtree(book.split('def grpC (')[1].split('noncomputable def grp (')[0])
    assert len(prof)==3100 and len(groups)==15582
    data=[{} for _ in range(21)]
    old=0
    for i in range(17):
        text=src('ColData'+str(i))
        for name,body in re.findall(r'def ([KW]\w+) : (?:KT CKey Profile|AT) :=\s*([^\n]+)',text):
            old+=len(body)
            if name.startswith('W'):continue
            c=int(name[1:].split('c')[0])
            for p,t,m,f,g in re.findall(r'kl (\[[\d, ]*\]) (\[[\d, ]*\]) (\d+) (\d+) (\d+)',body):
                p,t=literal_eval(p),literal_eval(t)
                assert fee(p)==int(f) and mult(t)==int(m)
                z=code(p,t)
                assert decode(z)==(p,t) and z not in data[c]
                data[c][z]=int(g)
    tree={}
    for i in range(4):
        for name,expr in re.findall(r'def (AW\w+) : AT :=\s*([^\n]+)',main_src('RetainedFrontAgg'+str(i))):
            tree[name]=leaves(expr,tree)
    keys=tables()
    lookup={}
    total=slots=0
    tags=[]
    for c,col in enumerate(data):
        if not col:continue
        size,lookup[c],words=build(col,tags)
        total+=size
        slots+=len(words)
        terms=[]
        for word in words:
            if word:
                p,t=decode(word>>14)
                g=(word&16383)-1
                assert 0<=g<15582 and groups[g][0]==len(t)
                terms.append((keys[g],fee(p)*mult(t)))
        assert hist(terms)==hist(tree['AW'+str(c)])
        print(c,len(col),len(words),size)
    demand=Counter()
    for chunk in generate():
        for p,c,t in chunk:
            if t[:2]==(3,0):continue
            erase=[j for j in p if A[j][0]>0 and A[j][1]<128 and A[j][2]>=3]
            for k in range(len(erase)+1):
                for rm in combinations(erase,k):
                    rest=[j for j in p if j not in rm]
                    ages=sorted(A[j][2] for j in rm)
                    z=code(rest,ages)
                    x=lookup[c](z)
                    assert x and decode(x>>14)==(rest,ages) and fee(rest)==fee(p)
                    g=(x&16383)-1
                    assert canon(t) in [prof[j] for j in groups[g][1]]
                    demand[c,z]+=1
    assert len(demand)==sum(map(len,data))
    print('pages',len(tags),max(Counter(x%(1<<64) for x in set(tags)).values()))
    print(sum(demand.values()),len(demand),slots,old,total,old-total)
if __name__=='__main__':
    main()
