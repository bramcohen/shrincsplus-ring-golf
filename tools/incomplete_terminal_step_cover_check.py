"""Compare direct and grouped sums over a small labeled word kernel."""
from collections import Counter
from itertools import product
from math import factorial

count = 0
for h in range(7):
    for r in range(h+1):
        for k in range(3):
            total, grouped = 0, Counter()
            for xs in product(range(3), repeat=h):
                n, a = xs.count(0), xs.count(1)
                p, q = xs[:r].count(0), xs[:r].count(1)
                z = 1
                for j in range(3):
                    z *= factorial(xs[:r].count(j))*factorial(xs[r:].count(j))
                for i in range(n+k+1):
                    weight = (i+1)*(n+p+1)*(a+q+1)
                    total += z * weight
                    grouped[n,a,p,q,i] = weight
                    count += 1
            assert total == factorial(r)*factorial(h-r)*sum(grouped.values())
print(count, "kernel terms")
