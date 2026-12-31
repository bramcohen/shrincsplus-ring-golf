"""Pareto frontier for disjoint direct load assignments."""
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from DirectRearShare2752 import row


def costs(q):
    saved = 8*sum(n*(1+int(x>0)) for x in range(q+1)
                  for c in range(q-x+1) for n in range(6,min(c,25)+1))
    extra = 0
    for j in range(6):
        a = 5-j
        for b in range(min(q-5,5-j)+1):
            for w in range(q-5-b+1):
                extra += 30*(a+1)
                for d in range(q-5-b-w+1):
                    z = int(w<=12)+int(w<=12 and d<=12 and d+w>12)+int(w+a>12)
                    extra += 14*z-2*int(w==0)
    return saved, extra


def reduction(q, threshold):
    r = row(q,threshold)
    return 11*r["high"]+r["applications"]-r["cached"]+r["scales"]-r["scalesUsed"]


def main(d,f,shared):
    assert __debug__
    assert sha256(d.read_bytes()).hexdigest()=="94637c1d86d553bfc19031712d9bc7f47166e328e5049e392ccceed6fc2d4bc0"
    text = (Path(__file__).resolve().parents[3]/"src"/"Uniform2752RetainAssembly.lean").read_text()
    old = list(map(int,re.findall(r"\d+",text.split("def pairTicks")[1].split("def pairCap")[0])))
    assert len(old)==28 and sum(old)==1016573717
    opened = d.read_text().splitlines()
    fine = f.read_text().splitlines(keepends=True)
    assert len(opened)==26 and len(fine)==28
    digest = sha256("".join(fine[:26]).encode()).hexdigest()
    front = {0:(0,"")}
    total = 0
    for q in range(3,29):
        i,key,dc = opened[q-3].split()
        j,fc,x = fine[q-3].split()
        assert int(i)==int(j)==q and key=="6,0,0"
        assert int(fc)==-(-(int(x,16)*10**6)//2**512)
        total += int(fc)
        saved,extra = costs(q)
        common = reduction(q,5) if shared else 0
        if shared:
            extra += common-reduction(q,6)
        nxt = {}
        for price,(ops,word) in front.items():
            for cap,delta,letter in [(old[q-1],0,"I"),(int(dc),-saved,"D"),(int(fc),extra,"K")]:
                new = price+cap
                nxt[new] = min(nxt.get(new,(10**12,"")),(ops+delta-common,word+letter))
        front = {}
        best = 10**12
        for cost in sorted(nxt):
            if nxt[cost][0]<best:
                front[cost] = nxt[cost]
                best = nxt[cost][0]
    assert fine[26].split()==[str(total),digest]
    print(shared,digest,len(front),total)
    ref = 1016573717
    for bound in (0,50000,100000,250000,500000,750000,1000000,1250000,1500000,ref-total):
        feasible = [(ops,c,w) for c,(ops,w) in front.items() if c<=ref-bound]
        if feasible:
            ops,c,w = min(feasible)
            print(bound,ref-c,74*ops,w)


if __name__=="__main__":
    for shared in (False,True):
        main(*map(Path,sys.argv[1:]),shared=shared)
