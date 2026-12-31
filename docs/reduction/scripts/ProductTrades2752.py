"""Price scalar replacements and their inverses in the projected source S."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import combinations
import csv
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as columns
import Uniform2754WorkerThreeTargets as targets

def dot(keys,vals):
    return tuple(sum((vals[k][i] for k in keys),Q(0)) for i in range(3))

def main(sizes,report):
    assert sha256(sizes.read_bytes()).hexdigest()=='430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    cost=Counter()
    for row in csv.DictReader(sizes.open(),delimiter='\t'):
        m=re.match(r'(?:Uniform2752FinalPProductCell|ProductScalar)(\d+)_(16|32)(?!\d)',row['module'])
        if m:cost[tuple(map(int,m.groups()))]+=int(row['bytes'])
    assert cost.keys()==columns.PRODUCT
    rows=report.read_text().splitlines(True)[-84:]
    assert sha256(''.join(rows).encode()).hexdigest()=='5156214cb9d03ee1bd81d2598fe22d101051c8c452e0737b18d7f15debd92f9b'
    actual={}
    for row in rows:
        q,u,*r=row.split()
        actual[int(q),int(u)]=tuple(map(Q,r))
    weight=targets.check_sources(columns)
    lit=columns.literal_rows()
    wide=targets.prices()
    universe=set(cost)
    chosen=set(wide)
    other=universe-chosen
    diff={}
    for k in universe:
        if k in chosen:
            m,h,f=wide[k]
            pr=m,f,4*h/7
            assert actual[k][:2]==pr[:2] and actual[k][2]<=pr[2]
        else:
            pr=actual[k]
        diff[k]=tuple(weight[k]*(l-r) for l,r in zip(lit[k],pr))
    full=columns.totals(lit,weight)
    limit=Q(29625),Q(9625)-targets.RESERVE,Q(704628,100)
    room=tuple(x-y+z for x,y,z in zip(limit,full,dot(chosen,diff)))
    print('room',*[float(x) for x in room])
    print('seven unused gross',sum(cost[k] for k in other),'all',sum(cost.values()))
    print('q u action grossB modelB mean fee diag B/diag')
    for k in sorted(universe,key=lambda k:-Q(cost[k],diff[k][2])):
        sign=1 if k in chosen else -1
        assert min(diff[k])>0
        print(*k,'spend' if sign>0 else 'buy',cost[k],sign*(cost[k]//3),
              *('%.9f'%float(x*sign) for x in diff[k]),'%.2f'%float((cost[k]//3)/diff[k][2]))
    # Optimistic: allow the cheapest diagonal of all common lanes for each Product.
    ideal={k: weight[k]*(lit[k][2]-actual[k][2]) for k in universe}
    best32=full[2]-sum(sorted(ideal.values(),reverse=True)[:32])
    print('best32',float(best32),'excess',float(best32-limit[2]))
    assert best32>limit[2]
    # Enumerate every one-for-one substitution retaining the other 32 chosen entries.
    def fits(a,b):
        return all(x-y<=z for x,y,z in zip(diff[a],diff[b],room))
    pairs=[(a,b) for a in chosen for b in other if fits(a,b)]
    print('pairs fitting',len(pairs),'best',sorted(((cost[a]-cost[b],a,b) for a,b in pairs),reverse=True)[:4])
    print('cheapest chosen by column',*[min((float(diff[k][i]),k) for k in chosen) for i in range(3)])
    def model(k):return cost[k]//3
    print('seven credit',sum(map(model,other)))
    print('unused lane improvement',float(sum(ideal[k]-diff[k][2] for k in chosen)))
    def changes(keys,cap):
        keys=sorted(keys)
        for n in range(len(keys)+1):
            if sum(sorted(diff[k][2] for k in keys)[:n])>cap:break
            for xs in combinations(keys,n):
                v=dot(xs,diff)
                if v[2]<=cap:
                    yield xs,v,sum(map(model,xs))
    budget=dot(other,diff)[2]+room[2]
    buys=list(changes(other,budget))
    spends=list(changes(chosen,budget))
    feasible=[]
    for xs,x,b in spends:
        for ys,y,c in buys:
            if all(r<=s+t for r,s,t in zip(x,y,room)):
                feasible.append((b-c,xs,ys,b,c))
    print('all',len(buys),len(spends),len(feasible),'max',max(feasible))
    print('best with deletion',max(t for t in feasible if t[1]))
    print('all drop',sum(map(model,chosen)),*[float(v) for v in dot(chosen,diff)])
    print('bound gross 7',sum(sorted(cost.values(),reverse=True)[:7]))
    print('cheapest possible 33 gross',sum(sorted(cost.values())[:33]))

if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
