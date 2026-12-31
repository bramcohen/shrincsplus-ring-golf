"""Check 26-bit bins and two-stage scattering against full mixed differences."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy

assert __debug__
shared = runpy.run_path(str(Path(__file__).with_name("ReaderEvalProjection2752.py")))
def scatter(z):
    assert 0 <= z < 1 << 312
    slices = (z * copies3) & mask3
    result = (slices * copies4) & mask4
    assert result == sum(((z>>(26*j))%(1<<26))<<(136*j) for j in range(12))
    return result


copies3 = sum(1 << (440*i) for i in range(3))
mask3 = sum(((1<<104)-1) << (544*i) for i in range(3))
copies4 = sum(1 << (110*i) for i in range(4))
mask4 = sum(((1<<26)-1) << (136*i) for i in range(12))
W = 312
R = 1 << W
H = sum(1 << (26*j+25) for j in range(12))
offset = scatter(H)
stats = Counter()
digest = sha256()
for b,r in [(0,255),(1,255),(2,1445),(8,2025)]:
    n,counts,terms = shared["grid"](b)
    direct = dict(terms)
    size = n+1
    guard = H*((R**size-1)//(R-1))
    rows = {}
    for t in product(range(size),repeat=3):
        fields = []
        for w in range(size):
            f = counts[t+(w,)]
            if f == 0:
                fields.append(0)
                continue
            k = (r//f).bit_length()-1
            x,y = 2048*f, (2048*r)>>k
            fields.append((2*x-y + ((y-x)<<26)) << (26*k))
        rows[t] = sum(v << (W*i) for i,v in enumerate(fields))
    visits = sum(1 for q in shared["evals"] if q[0]==b)
    planes = {(x,y):sum(rows[x,y,z]<<(W*size*z) for z in range(size))
              for x,y in product(range(size),repeat=2)}
    width = W*size*size
    allbits = (1<<width)-1
    bias = guard*((1<<width)-1)//((1<<(W*size))-1)
    masks = [allbits//((1<<(W*size))-1)*((1<<(W*(size-1)))-1),
             (1<<(W*size*(size-1)))-1]
    for step,mask in enumerate(masks):
        shift = W*size**step
        add = bias if step==0 else bias&mask
        planes = {k:v+add-((v>>shift)&mask) for k,v in planes.items()}
        assert all(0<=v<=allbits for v in planes.values())
    for axis in (1,0):
        planes = {(x,y):v+bias-planes.get((x+(axis==0),y+(axis==1)),bias)
                  for (x,y),v in planes.items()}
        assert all(0<=v<=allbits for v in planes.values())
    stats["updates"] += 4*len(planes)
    for t in product(range(size),repeat=3):
        parity = [0,0]
        for u in product((0,1),repeat=3):
            p = tuple(x+y for x,y in zip(t,u,strict=True))
            parity[sum(u)%2] += rows.get(p,0)
        even,odd = parity
        plus,minus = even+(odd>>W),odd+(even>>W)
        z = guard+plus-minus
        assert 0<=z<R**size
        x,y,k = t
        assert z == (planes[x,y]>>(W*size*k))%(R**size)
        stats["rows"] += 1
        stats["zero rows"] += z == guard
        stats["row uses"] += visits
        for i in range(size):
            e,o = (plus>>(W*i))%R,(minus>>(W*i))%R
            assert all(max((e>>(26*j))%(1<<26),(o>>(26*j))%(1<<26)) < 1<<25 for j in range(12))
            digit = (z>>(W*i))%R
            v = scatter(digit)-offset
            assert v == scatter(e)-scatter(o) == direct.get(t+(i,),0)
            stats["fields"] += 1
            stats["uses"] += visits
            stats["nonzero"] += visits if v else 0
            digest.update(f"{b} {t} {i} {v:x}\n".encode())
print(stats,digest.hexdigest())
