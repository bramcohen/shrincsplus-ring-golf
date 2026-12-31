"""Check variable cell strides and eight splits on the 33 live Product targets.

Adapted from ProductBatch2752 at 1ae4bcd6d. Run with python3 -I -B.
This reuses the pinned Columns inputs and Targets rational prices.
"""
from collections import Counter
from functools import cache
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C
import Uniform2754WorkerThreeTargets as T

B = 144
R = 1 << B
STRIDE = 55*B
stats = Counter()
DENSE = '--dense' in sys.argv
TOP_SHIFT = B*51


def states(j):
    for k in range(9):
        for x in range(10-k):
            for y in range(10-k-x):
                for h in range(10-k-x-y):
                    r = 9-k-x-y-h
                    for w in range(r+1):
                        if j == 0 and (not k or x+y+h+w):
                            continue
                        if j == 1 and h+w or j == 2 and w:
                            continue
                        if 4 <= j <= 10 and w not in (0,r):
                            continue
                        yield k,x,y,h,w


def kernel():
    common = C.page("CellCommon")
    base = C.Q(int(re.search(r"guardBase1Num : ℕ := (\d+)", common)[1]),
               int(re.search(r"guardBase1Den : ℕ := (\d+)", common)[1]))
    g = C.guard_inputs(common)
    edges = {}
    for key,group in C.edge_bank(C.page("EBankDefs")).items():
        assert sum(v for a,b,v,f,s in group) < 2**59
        assert all(0 <= i <= 13 for a,b,v,f,s in group for i,p in s)
        edges[key] = [(a,b,v,f,sum(p << (B*(13-i)) for i,p in s),len(s))
                      for a,b,v,f,s in group]

    @cache
    def fees(q):
        return C.guard_fees(q,*g,base)

    @cache
    def guard(q,k,d,h,w):
        stats['guard'] += 1
        n = q-k-d-h
        counts = C.arrivals(h,w,n-w)
        den = 79872**(n+h) << 204
        vec = [C.ceildiv(sum(c*v for c,v in zip(counts,row)),den)
               for row in fees(q)[k]]
        assert vec == sorted(vec,reverse=True)
        return C.padded(vec[0],sum(v << (B*r) for r,v in enumerate(vec[1:])))
    return edges,guard


def stage(keys,cells,edges,bank,j):
    # Save exactly 48 + max_shift + 13 input digits per cell.
    cell = (64 if j==3 else 61)*B
    low = (1 << cell)-1
    window = (1 << (cell-13*B))-1
    ones = window//(R-1)
    if DENSE:
        # Two adjacent digits per cell suffice for the scalar sums.
        tops = {s:sum(v << (2*B*i) for i,(v,p) in enumerate(row))
                for s,row in bank.items()}
    else:
        word = sum(1 << (cell*i) for i in range(len(keys)))
        panels = window*word
        starts = (R-1)*word
    packed = {s:sum((p & low) << (cell*i) for i,(v,p) in enumerate(row))
              for s,row in bank.items()}
    stats['packed'] += len(packed)
    @cache
    def contract(shape,k,x,y,m,role,older):
        stats['contractions'] += 1
        group = edges.get((shape,role,k,m),())
        if DENSE:
            both = acc = 0
        else:
            top = flat = acc = 0
        for a,b,v,f,poly,n in group:
            if DENSE:
                key = k+m-a-b,y+b,a,x,older
                both += (v + (f << B))*tops[key]
                if poly:
                    acc += packed[key]*poly
                else:
                    stats['flatOnly'] += 1
            else:
                p = packed[k+m-a-b,y+b,a,x,older]
                t = p & starts
                top += v*t
                flat += f*t
                acc += p*poly
            stats['edges'] += 1
            stats['shifts'] += n
        assert acc.bit_length() <= 65536
        if DENSE:
            assert both < 1 << (2*B*len(keys))
            return both,acc
        else:
            return top,((acc >> (B*13)) & panels) + flat*ones

    @cache
    def offers(i,k,d,h,w):
        q,u = keys[i]
        r,t,_ = cells[i]
        stats['offers'] += 1
        ans = C.offers(q,u,r,t,j,k,d,0,h,w)
        assert ans[0] + (sum(z[-1] for z in ans[1]) << 135) < 1 << STRIDE
        stats['groupTerms'] += len(ans[1]) * ((d+8)//8)
        assert ans[0] + (sum(z[-1] for z in ans[1]) << 135) < R**2
        merged = Counter()
        for *address,wt in ans[1]:
            merged[tuple(address)] += wt
        stats['merged'] += len(merged) * ((d+8)//8)
        return ans[0],[(*a,v) for a,v in merged.items()]

    used = set()
    @cache
    def bundle(i,shape,k,d,m,role,older,start):
        a = b = 0
        for x in reversed(range(start,min(start+8,d+1))):
            key = shape,k,x,d-x,m,role,older
            v,p = contract(*key)
            if DENSE:
                vf = v >> (2*B*i)
                a = (a << STRIDE) + (vf & (R-1))
                flat = (vf >> B) & (R-1)
                b = (b << STRIDE) + ((p >> (cell*i+13*B)) & window) + flat*ones
                stats['project'] += 1
            else:
                a = (a << STRIDE) + ((v >> (cell*i)) & (R-1))
                b = (b << STRIDE) + ((p >> (cell*i)) & window)
        # Four top copies let the same shift serve both projections.
        two = a + (a << B)
        return b + ((two + (two << (2*B))) << TOP_SHIFT)

    out = {}
    for k,d,y,h,w in states(j):
        if y:
            continue
        for start in range(0,d+1,8):
            width = min(8,d+1-start)
            rep = sum(1 << (STRIDE*x) for x in range(width))
            for i,(q,u) in enumerate(keys):
                shape = (0 if j == 0 else 1 if u == 16 else 2) if j < 2 else 4 if j <= 7 else 5
                pay,terms = offers(i,k,d,h,w)
                stats['terms'] += len(terms)*width
                stats['rows'] += width
                top,panel = pay*rep,pay*C.ONES*rep
                mask = C.PANEL*rep
                mask += ((R-1)*rep) << TOP_SHIFT
                panel += top << TOP_SHIFT
                for m,role,older,shift,wt in terms:
                    assert 0 <= shift <= (3 if j==3 else 0)
                    key = i,shape,k,d,m,role,older,start
                    if (key,shift) not in used:
                        used.add((key,shift))
                        group = edges.get((shape,role,k,m),())
                        stats['singleEdges'] += len(group)*width
                        stats['singleShifts'] += sum(e[-1] for e in group)*width
                        stats['single'] += width
                    b = bundle(*key)
                    panel += wt*((b >> (B*shift)) & mask)
                for x in range(start,start+width):
                    off = STRIDE*(x-start)
                    v = (panel >> (off+51*B)) & ((1 << (STRIDE-51*B))-1)
                    assert panel < 1 << (STRIDE*width)
                    assert v + 2**68 < R and top < 1 << (STRIDE*width)
                    p = (panel >> off) & C.PANEL
                    pair = C.padded(C.ceildiv(v,2**68),((p+C.ROUND) >> 68) & C.KEEP)
                    assert pair[0] < 2**76
                    row = out.setdefault((k,x,d-x,h,w),[])
                    assert len(row)==i
                    row.append(pair)
    assert set(out)==set(states(j))

    bundle.cache_clear()
    contract.cache_clear()
    offers.cache_clear()
    return out


def batch(keys,edges,guard):
    cells = [C.cell_inputs(q,u,C.page(f'Cell{q}_{u}Defs')) for q,u in keys]
    bank = {s:[guard(q,s[0],s[1]+s[2],*s[3:]) for q,u in keys] for s in states(11)}
    for j in reversed(range(11)):
        # Repartition by cell only between complete stages.
        width = 6 if j==3 else 7
        new = {s:[] for s in states(j)}
        for k in range(0,len(keys),width):
            sl=slice(k,k+width)
            out=stage(keys[sl],cells[sl],edges,{s:r[sl] for s,r in bank.items()},j)
            for s,row in out.items():
                new[s].extend(row)
        bank=new
        print(j,stats['contractions'],stats['merged'],flush=True)
    for i,(q,u) in enumerate(keys):
        roots = []
        for k in range(1,9):
            top,p = bank[k,0,0,0,0][i]
            roots.append([top]+[(p >> (B*(r+3))) & (R-1) for r in range(1,49)])
        roots.extend([cells[i][2][k]] for k in range(9,q+1))
        yield (q,u),roots


def main():
    assert __debug__
    prices = C.literal_rows()
    keys = [(q,16) for q in range(9,28)]+[(q,32) for q in range(12,26)]
    targets = T.prices()
    edges,guard = kernel()
    for key,roots in batch(keys,edges,guard):
        row,_,diag,_ = C.product_row(*key,roots)
        m,h,f = targets[key]
        assert (*row[:2],diag) == (m,f,4*h/7)
        prices[key] = (*row[:2],diag)
    assert len(prices)==84
    print(sorted(stats.items()),flush=True)
    print(*map(C.decimal,C.totals(prices,C.weights())))


if __name__ == '__main__':
    main()
