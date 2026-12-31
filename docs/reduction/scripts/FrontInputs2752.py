"""Recompute all historical rowL entries using the declared sparse lookups."""
from pathlib import Path
from ast import literal_eval
from hashlib import sha256
from collections import Counter
import re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from FrontConsumer2752 import show

REV='3ebc9588313a461fe839d02c28a575bafeb3e74a'
def src(n):
    return show(REV+':src/Uniform2752RetainedFront'+n+'.lean')

def sparse(s,name,upper,limit):
    block=s.split('def '+name+' : Nat → List (Nat × Nat)')[1].split('| _ => []')[0]
    result={}
    for line in block.strip().splitlines():
        m=re.fullmatch(r'\s*\| (\d+) => (\[.*\])',line)
        k=int(m[1])
        data=literal_eval(m[2])
        assert k<upper and k not in result
        assert all(0<=x<limit and v>=0 for x,v in data)
        assert len(data)==len(dict(data))
        result[k]=dict(data)
    return result

def main():
    assert __debug__
    bound=src('Bound')
    assert bound==show('8094f0511934f17a8e8b054f0d1b22bd21e299dd')
    rows={int(r):literal_eval(l) for r,l in re.findall(r'\| (\d+) => (\[[^\]]+\])',bound.split('def rowL :')[1])}
    assert len(rows)==20
    counts=Counter()
    for r,listed in sorted(rows.items()):
        base=src(f'MainR{r}')
        extra=src(f'ExtraR{r}')
        main=sparse(base,'lit',30,168)
        plus=sparse(extra,'litE',21,8)
        values=literal_eval(base.split('def mainTab : List Nat :=')[1].split('theorem tab')[0].strip())
        assert values==[sum(main.get(i,{}).get(t,0) for i in range(30)) for t in range(168)]
        assert f'| {r}, h, col => Uniform2752RetainedFrontMainR{r}.mainTab.getD (21 * h + col) 0 +\n      look h (Uniform2752RetainedFrontExtraR{r}.litE col)' in bound
        def H(h,c):
            return values[21*h+c]+plus.get(c,{}).get(h,0)
        calculated=[]
        for f in range(3):
            for z in range(7):
                scores=[sum(H(h,7*a+z) for a in range(f,3)) for h in range(8)]
                calculated.append(max(scores))
        assert calculated==listed
        counts.update(main=sum(map(len,main.values())),extra=sum(map(len,plus.values())),
                      cells=len(values),outputs=len(calculated))
        print(r,sha256(str(calculated).encode()).hexdigest())
    print(sorted(counts.items()))

if __name__=='__main__':
    main()
