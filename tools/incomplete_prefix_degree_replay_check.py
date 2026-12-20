"""Compare degree recursion with a direct trail sum subject to a level cutoff."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for width in range(1,6):
    for m in range(3):
        def trails(r,n):
            if r == width:
                yield ()
            elif n:
                for z in range(1, min(3,width-r)+1):
                    for tail in trails(r+z,n-1):
                        yield (z,)+tail
        def replay(r,n,i):
            if r == width:
                return int(i == e)
            if not n:
                return 0
            return sum(replay(r+z,n-1,i+1)+F(z,128)*replay(r+z,n-1,i)
                       for z in range(max(1,m),min(3,width-r)+1))
        for n in range(6):
            for e in range(n+1):
                direct = sum(prod(F(z,128) for z,b in zip(u,bits) if not b)
                             for u in trails(0,n) if all(z >= m for z in u)
                             for bits in product(range(2),repeat=len(u)) if sum(bits) == e)
                assert replay(0,n,0) == direct
                count += 1
print(count, "degree recurrence checks")
