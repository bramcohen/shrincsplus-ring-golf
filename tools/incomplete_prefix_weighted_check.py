"""Check the minimum remaining length while removing old helper names."""
from itertools import combinations, permutations
from fractions import Fraction as F
from math import prod

count = 0
for q in range(5):
    for d in range(q+1):
        def fee(i, z):
            return F(i+z+1, 17) if i < d else F(1, 2048)

        def roll(i, s, c):
            assert c <= len(s)+i
            if not i:
                return prod(F(q-d-j, 2048) for j in range(min(q-d+1, len(s))))
            return roll(i-1, s, c)+sum(fee(i-1, z)*roll(i-1, s-{z}, c) for z in s)

        for n in range(q+1):
            s = set(range(n))
            exact = sum(prod(fee(y, z) for y, z in zip(a, s))
                        for a in permutations(range(q), n))
            assert exact == roll(d, s, n-d)
            count += 1
print(count, "fresh and reused column splits checked")
