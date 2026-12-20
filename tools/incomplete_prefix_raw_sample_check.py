"""Check the samplewise moment identity with overlapping stopped cylinders."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod,factorial

count = 0
for q in range(1,5):
    samples = list(product(range(2),repeat=q))
    terms = list(product((-1,0,1),repeat=q))
    def accepts(z,y):
        return all(a==-1 or a==b for a,b in zip(z,y))
    for d in range(q+1):
        def cost(z):
            return factorial(d)*sum(prod(2**(v+1) for v in t) for t in combinations(z,d))
        raw = sum(F(cost(z),2**(q-z.count(-1))) for z in terms)
        direct = sum(cost(z) for y in samples for z in terms if accepts(z,y))
        assert raw == F(direct,len(samples))
        count += 1
print(count, "overlapping stopped-cylinder sums checked")
