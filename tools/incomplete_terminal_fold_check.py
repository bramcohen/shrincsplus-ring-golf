"""Verify both orders of the terminal fold at the two interpolation nodes."""
from incomplete_terminal_round_check import node,marked
from fractions import Fraction as F

for r in range(2,29):
    l,b=(4,6) if r<4 else (6,7) if r<8 else (7,8)
    m,w=r*(b-l),8*(r-1)-r*l
    for cut in (36,40):
        def evaluate(e):
            p=lambda i: node(3,e,i) if e else marked(3,r,i)
            v=[1+p(44-cut),1+2*p(44-cut)]
            for i in (44-cut-4,0):
                if cut==40 and i==0:
                    v=[v[0]+p(0)*v[1],0]
                    break
                v=[sum(F(k+j+1,3)*p(i+j)*v[j]*(1+p(i+5)) for j in range(2)) for k in range(2)]
            return v[0]
        assert evaluate(0)**m <= evaluate(l)**(m-w)*evaluate(b)**w
print("54 end fold chords")
