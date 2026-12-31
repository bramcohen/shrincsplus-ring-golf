"""Cross-check the two families of summands in the frozen signer source."""
from hashlib import sha256
from pathlib import Path
import re
import sys

assert __debug__
p = Path(sys.argv[1]) / 'SignLogHeapSchedule2752.lean'
assert sha256(p.read_bytes()).hexdigest() == '1ad05ab21c11235892ed5ab18d1e899e070745805c83f18693861075bfa1f6fd'
s = p.read_text()
old = []
for name in ('cap_sum', 'square_sum'):
    start = s.index('  cases l', s.index('theorem '+name))
    old.append(s[start:s.index('\n\n',start)])
# Exclude all space, all twin_cap uses even beyond the name cap,
# and all periods to reserve shorthand namespace rewrites.
gross = sum(len(''.join(t.replace('twin_cap','').replace('.','').split()).encode()) for t in old)
print('body floor',gross)
for k, end, c, q in [(2,512,101064,144058636),(1,992,101520,108655362),(0,512,98224,162441248)]:
    def rows(f):
        pat = rf'flat \({f} \.ht{k}\) (\d+) (\d+) (\d+)'
        return [tuple(map(int,m)) for m in re.findall(pat,s)]
    blocks = rows('capacity')
    assert rows('pair') == [(u//2,v//2,w*w) for u,v,w in blocks]
    a = 1
    for u,v,w in blocks:
        assert u == 2*a and v%2 == 0 and u<v
        b = v//2
        c -= (v-u)*w
        q -= (b-a)*w*w
        assert c >= 0 and q >= 0
        print(k,b,w,c,q)
        a = b
    assert (a,c,q)==(end,0,0)
print('reserved',5600,'remaining',gross-5600)
