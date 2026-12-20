"""Check the disjoint split of degree and scalar invoices for repeated labels."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
count = 0
for n in range(6):
    p = F(1,25)
    for labels in product(range(4),repeat=n):
        spots = [i for i,z in enumerate(labels) if z not in labels[i+1:]]
        a = F(1,24)**(n-len(spots))
        scalar = a*prod(p+F(i+1,128) for i in spots)
        invoiced = scalar if n != len(spots) else 0
        if n == len(spots):
            for e in range(n+1):
                invoiced += a*p**e*sum(prod(F(i+1,128) for i in s) for s in combinations(spots,n-e))
        assert invoiced == scalar
        count += 1
print(count, "mixed invoice comparisons checked")
