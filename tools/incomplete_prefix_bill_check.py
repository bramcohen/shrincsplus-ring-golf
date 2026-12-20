"""Check the weighted cover and the degree-by-degree bill on finite boxes."""
from fractions import Fraction as F
from itertools import product

for n in range(4,29):
    for b in (28,32,36,40,44):
        boxes = list(product(range(3),range(4)))
        weight = [F(1+i%3,3) for i in range(6)]
        hit = [[(x+y+i)%4 < 2 for x,y in boxes] for i in range(6)]
        event = [sum(a*h[j] for a,h in zip(weight,hit)) >= 1 for j in range(12)]
        mass = [F(sum(h),12) for h in hit]
        rate = [F(b+r,2**r) if r!=1 else 0 for r in range(n+1)]
        marks = [[1]+[F(i+r,4**r) for r in range(1,n+1)] for i in range(6)]
        budget = [sum(a*p*v[r] for a,p,v in zip(weight,mass,marks)) for r in range(n+1)]
        def dot(v):
            return sum(a*p for a,p in zip(rate,v))
        assert F(sum(event),12) <= sum(a*p for a,p in zip(weight,mass))
        assert sum(a*p*dot(v) for a,p,v in zip(weight,mass,marks)) == dot(budget)
print("125 weighted prefix bills")
