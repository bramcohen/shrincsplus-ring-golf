"""Check fiber sums after fixing one helper at one spot."""
from itertools import permutations
from math import prod

count = 0
for q in range(1, 7):
    for n in range(1, q+1):
        for z in range(n):
            for i in range(q):
                fee = sum(prod(1+j+a[j] for j in range(n))
                          for a in permutations(range(q), n) if a[z] == i)
                other = [j for j in range(n) if j != z]
                total = sum(prod(1+j+y for j, y in zip(other, b))
                            for b in permutations(set(range(q))-{i}, n-1))
                assert fee == (1+z+i)*total
                count += 1
print(count, "fixed-helper fiber sums checked")
