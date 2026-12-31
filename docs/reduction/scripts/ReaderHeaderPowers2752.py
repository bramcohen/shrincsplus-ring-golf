"""Compare nested ceilings with every direct HeaderTickets exponential."""
from hashlib import sha256
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderHeaderRates2752.py")))
R,hi,up,calls = (p[k] for k in ("R","hi","up","calls"))
coeff = [up(hi**r*R*2**32,R**r) for r in range(256)]
assert max(coeff)<1<<73
bank = sum(v<<(73*r) for r,v in enumerate(coeff))
for i in range(33*256):
    q,r = divmod(i,256)
    c = (bank>>(73*r))%(1<<73)
    assert c==coeff[r]
    assert up(c,1<<(32-q))==up(hi**r*R*2**q,R**r)
assert max(calls)<33*256
print(len(coeff),bank.bit_length(),max(calls),sum(calls.values()),len(calls),sha256(hex(bank).encode()).hexdigest())
