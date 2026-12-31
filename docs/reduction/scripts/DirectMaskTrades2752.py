"""Price coefficient pooling by mask cardinality on direct fine fees."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import DirectOpenRanks2752 as R

G = R.G


def pool(items,key):
    out = defaultdict(Counter)
    for m,row in items.items():
        out[key(m)] |= Counter(row)
    return out


def pooled_fees(q,k,books,front_key,rear_key):
    rear = defaultdict(list)
    fronts = []
    for first,last in books:
        fronts.append(pool({m:first[k,m] for m in range(1,16)},front_key))
        for key,tab in pool({v:row for v,row in last.items() if v>=0},rear_key).items():
            part = defaultdict(list)
            for (e,s,u),x in tab.items():
                if x:
                    part[e,s].append((u,x))
            rear[key].append(part)
    fees = {}
    for m in fronts[0]:
        terms = list(G.left_sums(q,k,[f[m] for f in fronts]))
        for v in rear:
            fees[m,v] = G.price_rows(terms,rear[v])
    return fees


def ordinary(v):
    return v.bit_count() if v<16 else v


def isolated(v):
    return v.bit_count() if v<16 else 5+int(v>=28)


def trial(q,source,books,grouped,panels,table):
    def value(panels):
        return G.contract(q,source[3],source[4],table,grouped,panels)
    base = [value([p]) for p in panels[:5]]
    coarse = value(panels[5:])
    assert G.sat.up(10**6*(coarse+sum(base)),G.X) == 87258352
    for name,left,right in [('poolpc',ordinary,isolated),('poolpop',ordinary,ordinary),
                            ('poolf',ordinary,int),('poolr',int,ordinary)]:
        changed = []
        for k,charges,empty in panels:
            if k<5:
                fs = pooled_fees(q,k,books,left,right)
                charges = {(m,v):fs[left(m),right(v)] if m else row
                           for (m,v),row in charges.items()}
            changed.append((k,charges,empty))
        cells = [value([p]) for p in changed[:5]]
        n = coarse+sum(cells)
        extra = [G.sat.up(10**6*(x-y),G.X) for x,y in zip(cells,base)]
        print(name,G.sat.up(10**6*n,G.X),*extra,flush=True)


if __name__ == "__main__":
    q = 22
    source = G.sat.books()
    table = G.sat.terminal_inputs()
    panels = list(G.price_inputs(q))
    books = [G.sat.prepare(q,big,nonempty=True) for big in range(2)]
    tags = R.broaden(q,source[2],0,0,7)
    grouped = G.grouped(q,G.early(q,(*source[:2],tags,*source[3:])))
    trial(q,source,books,grouped,panels,table)
