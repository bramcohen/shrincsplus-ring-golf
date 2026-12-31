"""Use fixed point squaring bounds for the final power in HeaderTickets."""
from collections import Counter
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderHeaderRates2752.py")))
R,lo,prices,args = (p[k] for k in ("R","lo","prices","power_args"))
P = 1<<208
coeff = [P*R**r//lo**r for r in range(256)]


def power(b,n,F):
    if n==0:
        return F,F
    if n==1:
        return b*(F//R),b*(F//R)
    a,c = power(b,n//2,F)
    mul,den = (b,F*R) if n%2 else (1,F)
    return a*a*mul//den,(c*c*mul+den-1)//den


for bits in (192,200,208,216,224):
    stats = Counter()
    F = 1<<bits
    peak = 0
    for (b,n,s),(x,y,r,ref) in zip(args,prices,strict=True):
        l,h = power(b,n,F)
        assert l*R**n<=F*b**n<=h*R**n
        peak = max(peak,h.bit_length())
        den = (P*F << (s//256))>>200
        lower = p["up"](l*coeff[r],den)
        upper = p["up"](h*(coeff[r]+int(r!=0)),den)
        assert lower<=ref<=upper
        stats["fast" if lower==upper else "fallback"] += 1
    print(bits,peak,stats)
