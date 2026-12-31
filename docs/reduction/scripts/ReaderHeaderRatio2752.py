"""Check exact interval rounding of all nontrivial HeaderTickets prices."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderHeaderRates2752.py")))
R,lo,prices = (p[k] for k in ("R","lo","prices"))
assert len(prices)==3087
for width in (192,200,208,216,224,256):
    D = 1<<width
    coeff = [D*R**r//lo**r for r in range(256)]
    assert coeff[0]==D and max(coeff[1:])<D
    bank = sum(v<<(width*r) for r,v in enumerate(coeff[1:]))
    stats = Counter()
    for x,y,r,ref in prices:
        if not r:
            z = (x+(1<<y)-1)>>y
            stats["unit"] += 1
        else:
            k = (bank>>(width*(r-1)))%D
            assert k*lo**r<=D*R**r<(k+1)*lo**r
            a = x*k
            z = (a+(1<<(width+y))-1)>>(width+y)
            if a+x>z<<(width+y):
                stats["fallback"] += 1
                z = p["up"](x*R**r,(1<<y)*lo**r)
            else:
                stats["fast"] += 1
        assert z==ref
    print(width,stats,sha256(hex(bank).encode()).hexdigest() if width==208 else "")
