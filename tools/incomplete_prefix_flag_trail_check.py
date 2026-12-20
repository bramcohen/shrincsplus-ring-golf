"""Compare flag accumulation with enumeration on short lists."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for n in range(6):
    for flags in product(range(4),repeat=n):
        def go(i,used):
            if i == n:
                return int(used in (6,9,15))
            bit = 1 << flags[i]
            return F(i+1,16)*go(i+1,used)+(0 if used & bit else F(1,8)*go(i+1,used|bit))
        total = F()
        for picks in product(range(2),repeat=n):
            marked = [flags[i] for i,x in enumerate(picks) if x]
            if len(set(marked))==len(marked) and sum(1<<f for f in marked) in (6,9,15):
                total += prod(F(1,8) if x else F(i+1,16) for i,x in enumerate(picks))
        assert go(0,0) == total
        count += 1
print(count, "flag trail products checked")
