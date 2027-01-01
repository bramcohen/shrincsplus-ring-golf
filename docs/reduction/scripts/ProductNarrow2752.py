"""Use 144-bit lanes and one combined clamp at the actual rank edge."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ProductMerge2752 import o,b,p,rows

S = 144
ones = sum(1 << (S*i) for i in range(48))
mask = (1<<(S*48))-1
rnd = ones*((1<<68)-1)
out = ones*((1<<76)-1)
low = sum(1 << (S*i) for i in range(4))
high = sum(1 << (S*(52+i)) for i in range(20))


def inputs(path,n,digest):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == digest
    entries = {}
    for line in data.splitlines():
        fields = list(map(int,line.split()))
        entries[tuple(fields[:n])] = fields[n:]
    assert rows.serialized(entries) == data
    return entries


def cell(q,u,scalar,edges,roots):
    values,radius = p.scalar(q,u,scalar)
    table = {k:b.guard_fee_inputs(q,k) for k in range(min(8,q)+1)}
    peak = peak_out = 0

    @cache
    def contract(j,k,x,y,m,role,old,shift,early):
        shape = p.block(j,u)[0]
        top = panel = 0
        assert 0 <= shift <= 4
        for a,d,mass,flat,shifts in edges[shape,role,k,m]:
            t,r = visit(j+1,k+m-a-d,y+d,a,x,old,True) if early and j < 3 else visit(j+1,k+m-a-d,y+d,a,x,old)
            top += mass*t
            panel += flat*t*ones
            for s,wt in shifts:
                assert 0 <= s < 20
                panel += wt*((r >> (S*(s+shift))) & mask)
        assert top < 1<<S
        return top,panel

    @cache
    def visit(j,k,x,y,h,w,early=False):
        nonlocal peak,peak_out
        assert min(k,x,y,h,w) >= 0 and k <= 8 and k+x+y+h+w <= min(q,9)
        assert (j != 1 or h+w == 0) and (j != 2 or w == 0)
        assert not 4 <= j <= 10 or w == 0 or k+x+y+h+w == min(q,9)
        if j == 11:
            n = q-k-x-y-h
            dist = p.arrivals(h,w,n-w,True)
            den = 2**204 * 79872**(n+h)
            g = [-(-sum(a*v for a,v in zip(dist,row,strict=True))//den) for row in table[k]]
            top = max(g)
            assert g[0] == top
            panel = sum(v << (S*i) for i,v in enumerate(g[1:]))
        else:
            top,terms = p.offers(q,u,j,k,x,y,h,w,radius)
            panel = top*ones
            for m,role,old,shift,wt in terms:
                t,r = contract(j,k,x,y,m,role,old,0 if early else shift,early)
                if early and shift:
                    r = ((r<<(4*S)) + t*low + (r>>(47*S))*high) >> ((4+shift)*S) & mask
                top += t*wt
                panel += r*wt
            peak = max(peak,(top+2**68-1).bit_length())
            assert peak <= S
            original = panel
            top = -(-top>>68)
            panel = ((panel+rnd)>>68) & out
        peak_out = max(peak_out,top.bit_length())
        assert peak_out <= 76 and panel & ~out == 0
        sentinel = ones << 143
        assert (sentinel+(panel<<S)+top-panel) & sentinel == sentinel
        padded = top*low+(panel<<(S*4))+(panel>>(S*47))*high
        left,right = padded>>(4*S),padded>>(3*S)
        assert left <= right and not ((left | (right-left)) & sentinel)
        if j < 11:
            left,right = original,(padded>>(4*S))<<68
            assert left <= right and not ((left | (right-left)) & sentinel)
        return top,padded

    fee = mean = Fraction(0)
    for k in range(1,q+1):
        mass = Fraction(comb(q,k)*(u-1)**(q-k),u**q)
        if k > 8:
            fee += mass*values[0][k]/p.SCALE
            mean += mass*values[0][k]/p.SCALE
        else:
            t,pad = visit(0,k,0,0,0,0)
            v = [(pad>>(S*(r+3)))%(1<<S) for r in range(1,49)]
            roots[q,u,k] = (t,sum(x<<(256*i) for i,x in enumerate(v)))
            w = mass/(p.REFUND**(q-k)*2**172)
            fee += w*(v[15] if u == 16 else Fraction(15*v[15]+67*v[16],82))
            mean += w*t
    reached = visit.cache_info().currsize
    cap = min(q,9)
    total = 0
    for k in range(min(q,8)+1):
        for x in range(cap-k+1):
            for y in range(cap-k-x+1):
                for h in range(cap-k-x-y+1):
                    for w in range(cap-k-x-y-h+1):
                        for j in range(12):
                            if j == 0 and (not k or x+y+h+w):
                                continue
                            if j == 1 and h+w or j == 2 and w:
                                continue
                            if 4 <= j <= 10 and w and k+x+y+h+w != cap:
                                continue
                            visit(j,k,x,y,h,w)
                            total += 1
    n = visit.cache_info().currsize
    assert n == total
    for k in range(1,min(8,q)+1):
        t,x = visit(0,k,0,0,0,0)
        a,y = visit(0,k,0,0,0,0,True)
        assert a == t
        v = [(y>>(S*(r+3)))%(1<<S) for r in range(1,49)]
        upper[q,u,k] = (t,sum(z<<(256*i) for i,z in enumerate(v)))
        for r,z in enumerate(v,1):
            d = z - (x>>(S*(r+3)))%(1<<S)
            assert d >= 0
            if d:
                differences[r] += 1
                if len(example) == 0:
                    example.append((q,u,k,r,d))
    contract.cache_clear()
    visit.cache_clear()
    return fee,mean,n,peak,peak_out,reached


if len(sys.argv) == 3:
    scalar = inputs(sys.argv[1],3,'84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0')
    raw = inputs(sys.argv[2],6,'8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056')
else:
    scalar,raw = rows.generate()
edges = b.pack_rank_edges(raw)
roots = {}
upper = {}
example = []
differences = [0]*49
states = seen = 0
fee = mean = Fraction(0)
for q,u in sorted(o.PRODUCT):
    f,m,n,x,y,reached = cell(q,u,scalar,edges,roots)
    print(q,u,n,x,y,reached,flush=True)
    seen += reached
    states += n
    fee += f*o.weight(u,q)
    mean += m*o.weight(u,q)
print(states,seen,len(roots),sha256(''.join(f'{q} {u} {k} {t:x} {p:x}\n' for (q,u,k),(t,p) in sorted(roots.items())).encode()).hexdigest())
print(o.nano(fee),o.nano(mean))
print("upper",sha256(''.join(f'{q} {u} {k} {t:x} {p:x}\n' for (q,u,k),(t,p) in sorted(upper.items())).encode()).hexdigest())
print("different",*differences)
print("example",example)
