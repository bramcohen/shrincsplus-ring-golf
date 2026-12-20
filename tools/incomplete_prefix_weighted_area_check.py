"""Test monotone spot bonuses for alternative upper bounds on slot rates."""
from fractions import Fraction as F
from math import prod
count = 0
for p in (F(),F(1,100),F(1,25)):
    for n in range(6):
        def bonus(i,rate):
            return 1+sum(rate(i,j)*F(1+j,16)/(1+p*F(1+j,16)) for j in range(n))
        for b in range(1,10):
            def rate(i,j):
                return F((i+j)%b,64)
            def cap(i,j):
                return F(b,64)
            actual = prod(bonus(i,rate) for i in range(n))
            assert 1 <= actual <= prod(bonus(i,cap) for i in reversed(range(n)))
            count += 1
print(count, "slot rate bonus checks")
