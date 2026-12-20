"""Summing by (mask, live) commutes with the direct one-label update."""
from collections import Counter
from itertools import product
items = [(i%16,i%3==0,i+1) for i in range(53)]
law = Counter()
for mask, live, weight in items:
    law[mask,live]+=weight
for prior in range(16):
    for total in range(6):
        def score(h,s):
            return 0 if s>total else (total-s+1)*(1+(prior&h))
        direct = sum(w*score(h,s) for h,s,w in items)
        via = sum(law[h,s]*score(h,s) for h,s in product(range(16),repeat=2) if s<2)
        assert direct==via
print("96 push tests")
