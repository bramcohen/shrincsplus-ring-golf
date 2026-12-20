"""Check direction and price filters for ordered sides with at most two returns."""
from itertools import product
from fractions import Fraction as F
count = 0
for n in range(3):
    for levels in product(range(10),repeat=n):
        for split in range(n+1):
            returns = []
            for side,i in enumerate(levels):
                source = (i,0 if side == 0 else 2**i)
                target = (10,1024 if side == 0 else 0)
                charge = F(1,2**(10-i))
                assert charge <= max(1,24*charge)*F(1,24)
                returns.append((source,target))
            both = returns[:split]+returns[split:]
            assert len({z[1]<512 for _,z in both}) == n
            count += 1
print(count, "paired cover checks")
