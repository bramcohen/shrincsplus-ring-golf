"""Exact matrix versus affine replay on the pair obscured by whole-tick rounding."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import Uniform2754WorkerThreeInteriorCheap as C
F = C.F
u, q = 64, 4
cases = [x for x in C.selected().values() if (x.u,x.q)==(u,q)]
assert len(cases)==52
old_terminal = F.terminal
F.terminal = lambda g: C.terminal(g, False)
try:
    matrix = []
    affine = []
    for x in cases:
        prices = F.P.rates(u,q,x.e,x.j,x.triple,cover_price=F.price)
        args = (u,q,x.j,x.triple,x.e,x.previous,prices)
        y = F.value(*args,blend=C.blend)
        ref = C.value(*args,C.PROFILES["affine"])
        assert 0 <= y <= ref <= x.x
        matrix.append(y)
        affine.append(ref)
finally:
    F.terminal = old_terminal
X = sum(x.x for x in cases)
Y = sum(matrix)
A = sum(affine)
assert 257*Y <= 256*X
weight = F.J.weights()[u,q]/(u**q*C.W.ROUND)
print("X Y A", X,Y,A)
print("256X - 257Y",256*X-257*Y)
print("old, exact, affine",*[float(weight*t) for t in (X,Y,A)])
print("net ticks",float(weight*Q(256*X-257*Y,256)))
print("peak scaled fraction",max((Q(y*257,x.x*256),x.j,x.triple)
                                 for y,x in zip(matrix,cases) if x.x))
