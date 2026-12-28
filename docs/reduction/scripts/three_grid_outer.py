"""Track one selected outer if all selected inner events use one word."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil, comb, perm
from pathlib import Path
import importlib.util

spec = importlib.util.spec_from_file_location('slots', Path(__file__).with_name('three_grid_slots.py'))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
U, S = V.U, V.S
spec = importlib.util.spec_from_file_location('idle', Path(__file__).with_name('three_grid_idle_rebate.py'))
idle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(idle)
IDLE = idle.idle_cap()
REFUND = [(IDLE.denominator**i, IDLE.numerator**i) for i in range(15)]


def up(v, n, d):
    return (v*n+d-1)//d


def selected(full, direct):
    # Both kernels are ceilings on the same grid. A tie can hide a
    # positive difference, so include an extra unit even in that case.
    out = defaultdict(list)
    for key in full.keys() | direct.keys():
        def weights(mat):
            return {row[:-1]: row[-1] for row in mat.get(key, ())}
        a, b = weights(full), weights(direct)
        for index in a.keys() | b.keys():
            x, y = a.get(index, 0), b.get(index, 0)
            assert x >= y >= 0
            if x:
                out[key].append((*index, x-y+1))
    return out


def step(d, st, matrices, *, choose=False, held=None, named=False, sample_weight=False,
         cut=28, labels=14, refund=REFUND):
    """Return ordinary states and states with a distinguished outer still held."""
    ordinary, slots = matrices
    if choose:
        ratio = max(26*U.prim(v)/U.witness(v, True) for v in range(max(d-1, 7), d+4))
    group = Counter()
    for (e, l, u, x, y, z, h, denied), v in st.items():
        for a, b, c, r, t, w in V.terms(u, x, y):
            m = up(v*w, *refund[a-b-c])
            left_x = x-b
            if b+c > 2:
                m <<= b+c
                b = c = 0
            if choose:
                # Remove one inactive label. The other outer choices in
                # this same word retain their full insertion allowances.
                if r:
                    p = (r-left_x)*ratio + left_x
                    group[e,l,a,b,c,r-1,t,z,h,denied,True] += up(m,p.numerator,52*p.denominator)
                if t:
                    group[e,l,a,b,c,r,t-1,z,h,denied,True] += up(m,t,52)
            elif named:
                group[e,l,a,b,c,r,t,z,h,denied,False] += up(m,1,52)
            else:
                group[e,l,a,b,c,r,t,z,h,denied,held is not None] += m
                if held is not None and d >= held+8:
                    cost = 4 if d <= held+12 else 1
                    group[e,l,a+1,b,c,r,t,z,h,denied,False] += up(m*cost,*refund[1])

    out = Counter(), Counter()
    for (e,l,a,b,c,u,x,y,h,denied,keep), v in group.items():
        mat = slots[d][e,l,a,b,c] if b+c else ordinary[d][e,l,a]
        for f,k,r,g,w in mat:
            amt = up(v,w,S)
            z = l+a-k-r-g
            if d == cut-4:
                assert not f
                out[keep][k,h+r,g+denied,u,x] += amt
            elif d == cut-12:
                for m,uu,xx,yy in U.sample(u,x,y,g):
                    weight = (u-uu)+4*(x-xx) if sample_weight else 1
                    if weight:
                        out[keep][f,k,uu,xx,yy,z,h+r,0] += up(amt,m*weight,comb(labels,3))
                if keep and g < 3:
                    cost = 4 if choose else 1
                    for m,uu,xx,yy in U.sample(u,x,y,g+1):
                        out[0][f,k,uu,xx,yy,z,h+r,0] += up(amt,m*cost,comb(labels,3))
            else:
                out[keep][f,k,u,x,y,z,h+r,g] += amt
    return out


def run(full, direct, tables):
    hit = tuple({d: selected(ms[d], ns[d]) for d in ms if d}
                for ms, ns in zip(full, direct))
    close = V.V.closing(tables, single=True, near=True, idle=IDLE, raw=True)

    def price(st, held=None):
        total = 0
        for (k,h,g,u,x), v in st.items():
            val = close(k+1,0,0,0,g,h,u,x)
            if held is not None:
                for i in range(3):
                    a,b,c = (int(i == j) for j in range(3))
                    discount = 3 if held+3+12 <= 28+4*i else 1
                    later = max(0,20-held)
                    val += up(close(k+1,a,b,c,g,h,u,x),512+discount*later,512**2*discount)
                val = up(val,*REFUND[1])
            total += v*val
        return U.P.rows.weight(10,0)*U.P.rows.unit_cap(0)*perm(14,3)*Q(total,2048**3*S**2)

    zero = Counter({(0,l,14-l,0,0,0,0,0): ceil(comb(14,l)*15**(14-l)*S*IDLE**(11-l)/16**14)
                    for l in range(1,15)})
    one, many = Counter(), Counter()
    before = {}
    for d in range(0,28,4):
        before[d] = zero
        if d == 16:
            names = step(d,zero,direct,sample_weight=True)[0]
        if d:
            many = step(d,many,full)[0]
            many.update(step(d,one,hit)[0])
            one = step(d,one,direct)[0]
            one.update(step(d,zero,hit)[0])
        zero = step(d,zero,direct)[0]
        print('coarse through',d,flush=True)
    total = price(zero)+price(many)
    print('direct',float(price(zero)),'multiple',float(price(many)),'single before',float(price(one)),flush=True)
    for mark in range(4,28,4):
        done, tagged = step(mark,before[mark],hit,choose=True)
        if mark == 20:
            done.update(step(mark,names,hit,named=True)[0])
        for d in range(mark+4,28,4):
            done = step(d,done,direct)[0]
            released, tagged = step(d,tagged,direct,held=mark)
            done.update(released)
        part = price(done)+price(tagged,mark)
        total += part
        print('single',mark,float(part),flush=True)
    booking = U.P.rows.read_interior(U.P.rows.WORD[10],27,0)
    ticks = ceil(total*2**32)
    print('total',float(total),ticks,'booking',booking,'remaining',booking-ticks)
    assert (ticks, booking) == (9061721531, 9245999665)


if __name__ == '__main__':
    run(V.build(False), V.build(True), U.tables())
