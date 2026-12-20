"""Check the degree scaling of ordered fees against the outgoing release envelope."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod
count = 0
for width in (16,32,64):
    for t in range(1,45):
        def point(s):
            l = 1<<s
            return max(F(1), F(2048*((width*l+2048)//2049-l//2049),l*(width-1)))
        g = max(point(s) for s in range(t,46))
        fees = (1,1,2,4,8)
        for d in range(6):
            exact = factorial(d)*sum(prod(F(x,2048)*g for x in a) for a in combinations(fees,d))
            raw = factorial(d)*sum(prod(a) for a in combinations(fees,d))
            assert exact == raw*(g/2048)**d
            count += 1
print(count, "scaled coefficient checks")
