"""Check marked convolution and joint survivor partition under a change of node."""
from fractions import Fraction as F
from incomplete_terminal_round_check import node,marked


def law(r,e):
    out = {(15,0,0):F(1)}
    for n in range(1,4):
        dst={}
        for (m,s,d),v in out.items():
            for i in range(4):
                for mark in (0,1):
                    x=marked(3,r,i) if e==0 else node(3,e,i)
                    price=x if mark else 2**(3-i)
                    key=(m & (15^(1<<i)),s+int(i==3),d+mark)
                    dst[key]=dst.get(key,0)+v*price/(2*n)
        out=dst
    return out


for r in range(2,29):
    l,b=(4,6) if r<4 else (6,7) if r<8 else (7,8)
    m,w=r*(b-l),8*(r-1)-r*l
    low,high=law(r,l),law(r,b)
    for key,x in law(r,0).items():
        assert x**m<=low[key]**(m-w)*high[key]**w
print("27 marked distributions")
