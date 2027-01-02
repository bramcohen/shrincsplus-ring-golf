"""Join RG, PO, dense scalar sums and late masks to the pinned PW evaluator."""
from hashlib import sha256
import sys

data = sys.stdin.buffer.read()
assert sha256(data).hexdigest() == '5092311fe3895e7cd2a52aca8ad2adb9d5686951d4c6bc446a63cc5fbac182d1'
s = data.decode()


def change(a,b):
    global s
    assert s.count(a)==1, a
    s = s.replace(a,b)


def between(a,b,value):
    change(s[s.index(a):s.index(b,s.index(a))],value)


change('B = 142','''import ReaderGuard2752 as RG
import ReaderOffer2752 as PO
B = 142''')
change('TOP_SHIFT = B*51','TOP_SHIFT = B*53')
change('        return C.guard_fees(q,*g,base)','''        data = C.guard_fees(q,*g,base)
        assert all(max(row)<1<<245 for rows in data for row in rows)
        return [[sum(v<<(RG.W*i) for i,v in enumerate(col)) for col in zip(*rows)] for rows in data]''')
between('        counts = C.arrivals','    return edges,guard','''        z = RG.packed(fees(q)[k],h,w,n-w)
        for lo,hi,shift in RG.masks(B):
            z = (z&lo) + ((z&hi)>>shift)
        assert all(((z>>(B*r))&(R-1)) >= ((z>>(B*(r+1)))&(R-1)) for r in range(48))
        return C.padded(z&(R-1),z>>B)
''')
change('    size = len(keys)','''    schedules = [PO.make(q,u,cells[i][1],stats) for i,(q,u) in enumerate(keys)]
    size = len(keys)''')
change('            ans = C.offers(q,u,r,t,j,k,d,0,h,w)','            ans = schedules[i](r,j,k,d,h,w)')
change('        packed = {s:sum(p << (CELL*i) for i,(v,p) in enumerate(row))','''        packed = {s:(sum(p << (CELL*i) for i,(v,p) in enumerate(row)),
                     sum(v << (2*B*i) for i,(v,p) in enumerate(row)))''')
change('            top = flat = acc = 0','            dense = acc = 0')
between('                p = packed[','                assert acc.bit_length()', '''                p,t = packed[k+m-a-b,y+b,a,x,older]
                assert f <= v
                dense += (v+(f<<B))*t
                if poly:
                    acc += p*poly
                else:
                    stats['zeroPoly'] += 1
''')
change('            ans = top,((acc >> (B*13)) & panels) + flat*ONES51','''            assert dense.bit_length() <= size*2*B
            ans = dense,acc >> (B*13)''')
between('                a = (a << STRIDE)', '        out = {}', '''                pair = v >> (2*B*i)
                top = pair & (R-1)
                flat = (pair >> B) & (R-1)
                panel = ((p >> (CELL*i)) & MASK51) + flat*ONES51
                assert top < 1<<133 and panel <= top*ONES51
                b = (b << STRIDE) + (top << TOP_SHIFT) + panel
            return b

''')
between('                    top,panel = pay*rep', '                    for m,role,older,shift,wt', '''                    parts = [pay*rep*(C.ONES+(1<<TOP_SHIFT)),0,0,0]
''')
between('                        a,b = bundle(*key)','                        stats[\'maxBits\']','''                        parts[shift] += wt*bundle(*key)
                    panel = parts[0]
                    for shift in (1,2,3):
                        if parts[shift]:
                            stats['late'] += 1
                            panel += (parts[shift] & (((R**2-1)*rep)<<TOP_SHIFT))
                            panel += (parts[shift] >> (B*shift)) & (C.PANEL*rep)
                    assert panel < 1 << (STRIDE*width)
                    for x in range(start,start+width):
                        off = STRIDE*(x-start)
                        v = (panel >> (off+TOP_SHIFT)) & (R**2-1)
                        assert v + 2**68 < R
''')
sys.stdout.write(s)
