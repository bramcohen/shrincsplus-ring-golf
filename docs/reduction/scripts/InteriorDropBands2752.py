"""Price dropping a selected interior partition for each individual date."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from InteriorStrictPairs2752 import C, T, F


def run():
    plan = T.load(Path(__file__).resolve().parents[3] / "src" / "Uniform2752InteriorBandPlan.lean")
    F.terminal = lambda g: C.terminal(g,False)
    for (u,q,j,b),digit in sorted(plan,key=lambda x:(x[0][1],x[0][0],x[0][2],x[0][3])):
        if len(sys.argv)>1 and q not in map(int,sys.argv[1:]):
            continue
        ends = list(T.frozen.caps(q,digit))
        if len(ends)==1:
            continue
        old = prev = 0
        for e in ends:
            p = F.P.rates(u,q,e,j,bool(b),cover_price=F.price)
            old += F.value(u,q,j,bool(b),e,prev,p,blend=C.blend)
            prev = e
        assert prev == q
        new = F.value(u,q,j,bool(b),q,0,p,blend=C.blend)
        print(q,u,j,int(b),digit,len(ends)-1,old,new,flush=True)


def prices(strict, changes, partial=False):
    from hashlib import sha256
    from math import ceil
    from fractions import Fraction
    from LowBillDimensions2752 import profile
    from InteriorStrictPairs2752 import check
    check(strict)
    plan = T.load(Path(__file__).resolve().parents[3] / "src" / "Uniform2752InteriorBandPlan.lean")
    digits = dict(plan)
    base = {}
    weights = {}
    for line in strict.read_text().splitlines():
        q,u,n,x,t = map(int,line.split())
        base[u,q] = x
        weights[u,q] = F.J.weights()[u,q]/(u**q*2**200)
        assert ceil(weights[u,q]*x) == t
    items = []
    seen = set()
    for line in changes.read_text().splitlines():
        q,u,j,b,d,k,x,y = map(int,line.split())
        key = (u,q,j,b)
        assert digits[key] == d and len(T.frozen.caps(q,d)) == k+1 and k > 0
        assert key not in seen and T.frozen.caps(q,0) == (q,)
        seen.add(key)
        ops = profile(j,b)
        gain = k*(9*ops["visited"]+2*ops["mix"])
        delta = weights[u,q]*(y-x)
        items.append((delta/gain,key,y-x,k,gain))
    if not partial:
        assert len(seen) == sum(len(T.frozen.caps(q,d))>1 for (u,q,j,b),d in plan)
    items.sort()
    def ticks(values):
        total = sum(ceil(weights[key]*x) for key,x in values.items())
        return 3752528+ceil(Fraction(257*total,256))
    print("start",len(items),ticks(base))
    for extra in [0,1,5,10,20,50,100,200,290]:
        limit = 2239234048 + extra*2**20
        current = dict(base)
        candidate = dict(digits)
        saved = removed = 0
        for ratio,(u,q,j,b),delta,k,gain in items:
            current[u,q] += delta
            if ticks(current) <= limit:
                candidate[u,q,j,b] = 0
                removed += k
                saved += gain
            else:
                current[u,q] -= delta
        result = bytes(48+candidate[key] for key,_ in plan)
        print(extra,removed,saved,ticks(current),sha256(result).hexdigest())


if __name__ == "__main__":
    if sys.argv[1:2] == ["--price"]:
        prices(Path(sys.argv[2]),Path(sys.argv[3]))
    else:
        run()
