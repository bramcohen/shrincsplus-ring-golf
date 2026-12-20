"""Verify all small fixed-set powers after multiplying by a common guard pool."""
from fractions import Fraction as F
from incomplete_guard_round_check import up

count = 0
for h in range(1,5):
    for r in range(h+1):
        if r == 1:
            continue
        for a in range(7):
            pool = F(7*h,1020**(h+1))
            c = pool*F(2**(a*(h-r)),2048**h)
            def price(e):
                return c*up(8,F(2**(8*a),2**((8-e)*min(2,a))),64)**r
            if not r:
                assert c == price(4)
            else:
                l,b = (4,6) if r<4 else (6,7)
                m,w = r*(b-l),8*(r-1)-r*l
                v = max(2**max(a-i,0)*up(r,F(1,2**(min(2,max(a-i,0))+max(0,i-a)*(r-1))),128)
                        for i in (0,1))
                assert (c*v**r)**m <= price(l)**(m-w)*price(b)**w
            count += 1
print(count,"fixed-set power checks")
