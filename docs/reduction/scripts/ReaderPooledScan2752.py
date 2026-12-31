"""Test division-free endpoint comparisons against Alias29Pooled's original formula."""
from pathlib import Path
import runpy
from math import factorial

assert __debug__
f = runpy.run_path(str(Path(__file__).with_name("ReaderPooledForms2752.py")))
Q = (1<<40)*1000000
counts = [0,0,0]
for (cap,values),a in zip(f["entries"],f["scales"],strict=True):
    for k,t in enumerate((745,820,828)):
        b = ((1<<40)+cap)*t
        ns = values[2*k:2*k+2]
        ds = [1,1]
        for j,p in enumerate(f["banks"][k][1:],1):
            m = a*(1000 if j<=28 else a)
            for y,d in enumerate(f["den"]):
                ns[y] *= b
                ds[y] *= j*d
                n0 = b**j*values[2*k+y]
                d0 = factorial(j)*d**j
                assert (ns[y],ds[y]) == (n0,d0)
                v = f["up"](n0,d0)
                for i,r in enumerate((p*m,v*Q,v*Q-1)):
                    assert r>=0
                    assert (ns[y] <= r//Q*ds[y]) == (v*Q<=r) == (i!=2)
                    counts[i] += 1
assert counts==[5292]*3
print(counts)
