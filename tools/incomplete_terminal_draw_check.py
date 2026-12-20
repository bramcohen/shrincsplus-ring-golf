"""The average of the full-row guard sum equals the sum of restricted averages."""
from itertools import combinations,product
from fractions import Fraction as Q

for n in range(5):
    for fresh in range(n+1):
        groups = [tuple(range(fresh))+t for d in range(min(n-fresh,4-fresh)+1)
                  for t in combinations(range(fresh,n),d)]
        def bill(x,T):
            return Q(1,4**len(T)) if (x[0]+sum(x[1+i] for i in T))%3==0 else 0
        full = sum(bill(x,T) for x in product(range(3),repeat=n+1) for T in groups)
        local = sum(Q(1,4**len(T))*Q(1,3) for T in groups)
        assert full/3**(n+1)==local
print("15 guard draw sums")
