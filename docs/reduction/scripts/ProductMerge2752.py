"""Dominating Product windows. Run at repository root with python3 -I -B."""
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from generators import CandidateProduct as p, CandidatePinnedBounds as b
from generators import CandidateOrdinaryTables as o, CandidateProductRows as rows

KEYS = {
    'full': lambda k,x,y,h,w: (k,x,y,h,w),
    'blocked': lambda k,x,y,h,w: (k,x+y,h,w),
    'age': lambda k,x,y,h,w: (k,x,y,h),
    'count': lambda k,x,y,h,w: (k,x+y+h+w),
    'center': lambda k,x,y,h,w: k,
}


def join(left, right):
    a,x = left
    c,y = right
    # Inputs have at most 188 bits in each 256-bit position.
    ge = (((b.PANEL_ONES << 255) + x - y) >> 255) & b.PANEL_ONES
    mask = (ge << 256) - ge
    return max(a,c), (x & mask) | (y & ~mask)


def cell(q, u, scalar, edges, *, observe=None):
    values, radius = p.scalar(q,u,scalar)
    pages = [{(k,0,0,0,0) for k in range(1,min(q,8)+1)}]
    actions = []
    for j in range(11):
        shape = p.block(j,u)[0]
        page = {}
        children = set()
        for state in pages[j]:
            k,x,y,h,w = state
            pay,terms = p.offers(q,u,j,*state,radius)
            page[state] = pay, terms
            for m,role,old,shift,wt in terms:
                for a,d,*_ in edges[shape,role,k,m]:
                    children.add((k+m-a-d,y+d,a,x,old))
        pages.append(children)
        actions.append(page)
    table = {k:b.guard_fee_inputs(q,k) for k in range(min(q,8)+1)}
    guard = {}
    for state in pages[11]:
        k,x,y,h,w = state
        n = q-k-x-y-h
        dist = p.arrivals(h,w,n-w,True)
        den = 2**204*(2048*39)**(n+h)
        g = [-(-sum(a*v for a,v in zip(dist,row))//den) for row in table[k]]
        assert max(g) == g[0] < 2**188
        guard[state] = g[0],sum(v << (256*i) for i,v in enumerate(g[1:]))

    def run(key):
        total = 0
        for j in reversed(range(12)):
            @cache
            def contract(k,x,y,m,role,old):
                top = panel = 0
                for a,d,mass,flat,shifts in edges[shape,role,k,m]:
                    t,r = child[key(k+m-a-d,y+d,a,x,old)]
                    top += mass*t
                    panel += flat*t*b.PANEL_ONES
                    for s,wt in shifts:
                        panel += wt*((r >> (256*s)) & b.PANEL_MASK)
                assert top < 2**256
                return top,b.pad_panel(top,panel)

            shape = p.block(j,u)[0]
            page = {}
            for state in pages[j]:
                k,x,y,h,w = state
                if j == 11:
                    val = guard[state]
                else:
                    top,terms = actions[j][state]
                    panel = top*b.PANEL_ONES
                    for m,role,old,shift,wt in terms:
                        t,r = contract(k,x,y,m,role,old)
                        top += t*wt
                        panel += wt*((r >> (256*(shift+4))) & b.PANEL_MASK)
                    assert top+2**68 <= 2**256
                    val = -(-top >> 68), ((panel+b.ROUND_68) >> 68) & b.OUT_PANEL_MASK
                if observe is not None:
                    observe(j,state,*val)
                idx = key(*state)
                page[idx] = join(page[idx],val) if idx in page else val
            contract.cache_clear()
            total += len(page)
            child = {idx:(t,b.pad_panel(t,r)) for idx,(t,r) in page.items()}
        fee = mean = F(0)
        for k in range(1,q+1):
            mass = F(comb(q,k)*(u-1)**(q-k),u**q)
            if k > 8:
                fee += mass*values[0][k]/p.SCALE
                mean += mass*values[0][k]/p.SCALE
            else:
                t,r = page[key(k,0,0,0,0)]
                a,c = [(r >> (256*i)) & b.SLOT_MASK for i in (15,16)]
                weight = mass/(p.REFUND**(q-k)*2**172)
                fee += weight*(a if u == 16 else F(15*a+67*c,82))
                mean += weight*t
        return fee,mean,total
    if observe is not None:
        return run(KEYS["full"])
    return {name:run(key) for name,key in KEYS.items()}


def main():
    scalar,raw = rows.generate()
    edges = b.pack_rank_edges(raw)
    sums = {name:[F(0),F(0),0] for name in KEYS}
    for q,u in sorted(o.PRODUCT):
        weight = o.weight(u,q)
        result = cell(q,u,scalar,edges)
        for name,(fee,mean,size) in result.items():
            assert fee >= result['full'][0] and mean >= result['full'][1]
            sums[name][0] += fee*weight
            sums[name][1] += mean*weight
            sums[name][2] += size
        print(q,u,*(o.nano(weight*(r[0]-result['full'][0])) for r in result.values()),flush=True)
    assert tuple(map(o.nano,sums['full'][:2])) == (9445010844633,27802602123923)
    for name,(fee,mean,size) in sums.items():
        print(name,size,o.nano(fee),o.nano(mean),o.nano(fee-sums['full'][0]),o.nano(mean-sums['full'][1]))


if __name__ == '__main__':
    main()
