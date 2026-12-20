"""Power inequality through every terminal interpolation ratio, including endpoints."""
from math import prod

for r in range(2,29):
    l,b = (4,6) if r<4 else (6,7) if r<8 else (7,8)
    m,w = r*(b-l),8*(r-1)-r*l
    assert 0<=w<m
    for count in range(10):
        def terms(j):
            return [(i+1)**(m-j)*(2*i+3)**j for i in range(count)]
        for f in (sum,prod):
            assert f(terms(w))**m <= f(terms(0))**(m-w)*f(terms(m))**w
print("540 sum and product checks")
