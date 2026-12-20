"""Test injecting stopped histories into quotes decoded by date vectors."""
from itertools import product
from fractions import Fraction as F
count = 0
for n in range(1,5):
    histories = list(product(range(3),repeat=n))
    def rate(r):
        return F(1+sum(r),2048)
    for sample in product(range(2),repeat=n):
        active = [r for r in histories if all(i>=x for i,x in zip(r,sample))]
        quotes = [(r,k) for r in active for k in range(1+(sum(r)%2))]
        picked = [(r,0) for r in active]
        assert set(picked)<=set(quotes) and len(set(picked))==len(active)
        assert sum(map(rate,active))<=sum(rate(r) for r,k in quotes)
        count += 1
print(count, "date-labeled trace comparisons checked")
