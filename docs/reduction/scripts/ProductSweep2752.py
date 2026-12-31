"""Check every reached lane of the integer Product comparison."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from ProductMerge2752 import cell, o, b, rows, F


def read(path,n,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    out = {}
    for line in data.splitlines():
        fields = list(map(int,line.split()))
        out[tuple(fields[:n])] = fields[n:]
    assert rows.serialized(out) == data
    return out


if len(sys.argv) == 3:
    scalar = read(Path(sys.argv[1]),3,'84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0')
    raw = read(Path(sys.argv[2]),6,'8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056')
else:
    scalar,raw = rows.generate()
edges = b.pack_rank_edges(raw)
sizes = Counter()
roots = {}
fee = mean = F(0)
for q,u in sorted(o.PRODUCT):
    def observe(j,state,t,p):
        k,x,y,h,w = state
        assert k <= min(q,8) and sum(state) <= min(q,9) and min(state) >= 0
        if j == 0:
            assert k and x == y == h == w == 0
            roots[q,u,k] = (t,p)
        if j == 1:
            assert h == w == 0
        if j == 2:
            assert not w
        if 4 <= j <= 10:
            assert w == 0 or sum(state) == min(q,9)
        assert 0 <= t < (1<<188) and p & ~b.OUT_PANEL_MASK == 0
        # Digit i compares lane i to i+1. The sentinel prevents borrowing.
        check = ((b.PANEL_ONES<<255) + (t+(p<<256)) - p) >> 255
        assert check & b.PANEL_ONES == b.PANEL_ONES
        sizes[j] += 1

    f,m,n = cell(q,u,scalar,edges,observe=observe)
    fee += f*o.weight(u,q)
    mean += m*o.weight(u,q)
    print(q,u,n,flush=True)
assert (o.nano(fee),o.nano(mean)) == (9445010844633,27802602123923)
print('states',sum(sizes.values()),*(sizes[j] for j in range(12)))
print('roots',len(roots),sha256(''.join(f'{q} {u} {k} {t:x} {p:x}\n' for (q,u,k),(t,p) in sorted(roots.items())).encode()).hexdigest())
print(o.nano(fee),o.nano(mean))
