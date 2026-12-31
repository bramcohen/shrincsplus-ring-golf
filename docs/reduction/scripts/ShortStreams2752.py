"""Round-trip packed paths and checked column references with a shared profile book."""
from ast import literal_eval
from pathlib import Path
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from LowBillKernelPilot2752 import src

def canon(t):
    a,b,c,d=t
    return a,b,c,tuple(d)
def pages(xs,w):
    chunks=[]
    for start in range(0,len(xs),64):
        v=xs[start:start+64]
        assert all(0<=x<1<<w for x in v)
        chunks.append(sum(x<<(w*i) for i,x in enumerate(v)))
    def read(i):
        assert 0<=i<len(xs)
        return (chunks[i//64]>>(w*(i%64)))&((1<<w)-1)
    assert [read(i) for i in range(len(xs))]==xs
    return read,sum(len(hex(c))+2 for c in chunks)
def main():
    assert __debug__
    book=src("ColGroups").split("def profC (")[1].split("noncomputable def profOf")[0]
    profs=[]
    tokens=iter(re.findall(r'if n < (\d+) then|(\[\(.*?\)\])(?= else|\s*$)',book))
    def walk():
        test,leaf=next(tokens)
        if test:
            walk()
            assert len(profs)==int(test)*64
            walk()
        else:
            profs.extend(map(canon,literal_eval(leaf)))
    walk()
    assert not list(tokens)
    ids={p:i for i,p in enumerate(profs)}
    assert len(ids)==len(profs)<4096
    init=len(profs)
    short=src("ShortData")
    sl=[]
    old=0
    for j in range(24):
        literal=short.split(f'def sl{j} : List (List Nat) :=')[1].split("theorem")[0].strip()
        sl.append(literal_eval(literal))
        old+=len(literal)
    seen={}
    pa=pb=0
    for m in range(6):
        s=src('SetsData'+str(m))
        for key,j,start,n in re.findall(r'def pc(\d+) : .*?slOf (\d+)\).drop (\d+)\).take (\d+)',s):
            j,start,n=map(int,(j,start,n))
            pc=sl[j][start:start+n]
            assert len(pc)==n<2048
            loc={tuple(p):i for i,p in enumerate(pc)}
            assert len(loc)==n
            codes=[sum((a+1)<<(7*i) for i,a in enumerate(p[1:])) for p in pc]
            get,r=pages(codes,28)
            pa+=r
            def path(i):
                x=get(i)
                return [j]+[v-1 for k in range(4) if (v:=((x>>(7*k))&127))]
            assert [path(i) for i in range(n)]==pc
            seen[int(key)]=(j,pc)
            literal=s.split(f'def L{key} :')[1].split(':=')[1].strip().split('\n\n')[0]
            old+=len(literal)
            for col in literal_eval(literal):
                for _,t in col:
                    z=canon(t)
                    if z not in ids:
                        ids[z]=len(profs)
                        profs.append(z)
                words=[loc[tuple(p)]+(ids[canon(t)]<<11) for p,t in col]
                read,r=pages(words,23)
                pb+=r
                for i,(p,t) in enumerate(col):
                    z=read(i)
                    assert path(z%2048)==p and profs[z>>11]==canon(t)
    assert len(seen)==44
    for j in range(24):
        assert [p for i in range(44) if seen[i][0]==j for p in seen[i][1]]==sl[j]
    assert len(profs)<=4096 and profs[init:]==[(3,0,0,(0,0,0,0,0))]
    extra=sum(len(str((a,b,c,list(d))))+2 for a,b,c,d in profs[init:])
    print(init,extra,len(profs),sum(map(len,sl)),old,pa,pb,old-pa-pb)
if __name__=="__main__":
    main()
