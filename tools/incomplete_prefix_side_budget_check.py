"""Compare a shared upper bound for all fuel values with the full recurrence."""
from fractions import Fraction as F

count = 0
for end in range(7):
    for gap in range(4):
        arcs = [(a,b) for a in range(end) for b in range(a+1, min(a+3,end)+1)]
        def total(n, prev, r):
            if not n:
                return F(r == end)
            return F(r == end)+sum(F(1+a+b,64)*total(n-1,r+gap,b)
                                   for a,b in arcs if prev < a <= r+gap and r < b)
        for n in range(8):
            for k in range(n+1):
                assert total(k,-1,0) <= total(n,-1,0)
                count += 1
print(count, "side budget comparisons checked")
