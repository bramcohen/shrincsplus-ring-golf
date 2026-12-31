"""Certify a sufficient signed radix for every SmallReplay table and compare the targets."""
from hashlib import sha256
from pathlib import Path
import runpy

assert __debug__
pilot = runpy.run_path(str(Path(__file__).with_name("ReaderSmallGroup2752.py")))
R = pilot["R"]
digest = sha256()
checks = 0
for s,table in pilot["raw_tables"].items():
    width = 128 if s<4 else 160
    B = 1<<width
    terms = [(a%R,a//R,c%R,c//R,h) for a,c,h in table]
    U = max(max(a+v,c+d,1) for a,v,c,d,h in terms)
    H = sum(abs(h) for a,v,c,d,h in terms)
    assert U < 1<<(15 if s<4 else 18)
    assert H < 1<<(12 if s<4 else 15)
    assert H*U**8 < B//2
    peak = 0
    for k in range(9):
        for m in range(9-k):
            target = [(pilot["low"][s,k]>>(192*(9*m+i)))%(1<<192) for i in range(k+m+1)]
            peak = max(peak,max(target))
            assert max(target)<B//2
            ref = sum(t<<(width*i) for i,t in enumerate(target))
            actual = sum(h*(a+B*v)**k*(c+B*d)**m for a,v,c,d,h in terms)
            assert actual==ref
            digest.update(f"{s} {k} {m} {actual:x}\n".encode())
            checks += 1
    print(s,width,U,H,peak.bit_length(),(H*U**8+peak).bit_length())
print(checks,digest.hexdigest())
