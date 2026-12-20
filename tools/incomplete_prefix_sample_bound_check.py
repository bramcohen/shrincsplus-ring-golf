"""Check the samplewise trace bound after averaging over targets and buckets."""
from itertools import product
from fractions import Fraction as F
count=0
for n in range(1,5):
    samples = list(product(range(2),repeat=n))
    for d in range(n+1):
        def events(x,y):
            return [i for i in range(n) if y[i]==x[i] or i==d]
        def pay(i,x,y):
            return (1+x[i]+y[i])**d
        raw = sum(sum(pay(i,x,y) for i in events(x,y)) for x in samples for y in samples)
        budget = sum(sum(pay(i,x,y) for i in range(n)) for x in samples for y in samples)
        scale = F(1,2048)**d
        assert scale*raw/len(samples)**2 <= scale*budget/len(samples)**2
        count += 1
print(count, "samplewise budget comparisons checked")
