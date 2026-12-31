"""Audit the extra conditions for full tree equality at main 782f528e2."""
from ast import literal_eval
from pathlib import Path
from collections import Counter
import re


def src(n):
    return (Path(__file__).resolve().parents[3]/"src"/("Uniform2752"+n+".lean")).read_text()
def tables():
    m=src('RetainedFrontMenus')
    pages={int(i):literal_eval(a) for i,a in re.findall(r'def kofC(\d+) : List Nat :=\s*(\[[^\]]+\])',m)}
    tokens=iter(re.findall(r'if n < (\d+) then|kofC(\d+)',m.split('def kofC (n')[1].split('def kofT')[0]))
    rows=[]
    def scan():
        test,leaf=next(tokens)
        if test:
            scan()
            assert len(rows)==int(test)*64
            scan()
        else:
            assert len(rows)==int(leaf)*64
            rows.extend(pages[int(leaf)])
    scan()
    assert not list(tokens) and len(rows)==15582 and max(rows)==2990
    return rows

def leaves(body,tree,check):
    token=iter(re.findall(r'an (\d+)|al (\d+) (\d+)|(A?W\w+)',body))
    def walk():
        node,k,w,ref=next(token)
        if ref:return tree[ref]
        if node:
            left,right=walk(),walk()
            if check:
                assert left[-1][0]<int(node)<=right[0][0]
            return left+right
        return [(int(k),int(w))]
    result=walk()
    assert not list(token)
    return result

def hist(xs):
    assert max(k for k,w in xs)<2991
    R=1<<40
    assert sum(w for k,w in xs)<R
    return sum(w<<(40*k) for k,w in xs)
def main():
    assert __debug__
    keys=tables()
    tree={}
    chunks={}
    prefix="InteriorBandSieveCol"
    full=src(prefix+"All")
    for n in [prefix+"Data"+str(i) for i in range(17)]+["RetainedFrontAgg"+str(i) for i in range(4)]:
        data=src(n)
        for name,expr in re.findall(r'def (A?W\w+) : AT :=\s*([^\n]+)',data):
            assert name not in tree
            tree[name]=leaves(expr,tree,name.startswith("AW"))
        chunks.update(re.findall(r'def (ch\d+c\d+) : Chunk := .*?, (W\w+)\)',data))
    allcols=full.split("def ChOf (c : Nat) : List Chunk := [")[1].split("].getD")[0].split(", ")
    cnt=Counter()
    for c,name in enumerate(allcols):
        if name=='[]':continue
        assert name=='Ch'+str(c)
        refs=full.split('def '+name+' : List Chunk := [')[1].split(']')[0].split(', ')
        xs=[(keys[k],v) for r in refs for k,v in tree[chunks[r]]]
        ys=tree['AW'+str(c)]
        assert hist(xs)==hist(ys)
        assert {k for k,w in xs}<={k for k,w in ys}
        assert len({k for k,w in ys})==len(ys)
        print(c,len(xs),len(ys),min(w for k,w in xs),min(w for k,w in ys))
        cnt.update(columns=1,inputs=len(xs),leaves=len(ys),zeros=sum(w==0 for k,w in xs))
    print(sorted(cnt.items()))
if __name__=="__main__":
    main()
