"""Compare nested kernel loops with the sum over feasible stage indices."""
from itertools import product

count = 0
for cap in range(6):
    for k in range(cap+1):
        for h in range(cap-k+1):
            for r in range(h+1):
                nested = [(n,i,t,a,d) for n in range(cap-k+1) for i in range(n+k+1)
                          for t in range(h+1) for a in range(r+1) for d in range(r+1)
                          if n+t <= h and a+d <= r and h-n-t+k+n <= cap]
                flat = [(n,i,t,a,d) for n,i,t,a,d in product(
                    range(cap-k+1), range(cap+1), range(h+1), range(r+1), range(r+1))
                        if i <= n+k and n+t <= h and a+d <= r]
                assert nested == flat
                count += len(flat)
print(count, "feasible indices per mask")
