"""Compare the flag recurrence and an age-filtered sum of individual paths."""
from fractions import Fraction as F
from functools import lru_cache
count = 0
for stop in range(6):
    def routes(r,n):
        if r == stop:
            yield ()
        elif n:
            for z in range(r+1,min(stop,r+2)+1):
                for tail in routes(z,n-1):
                    yield (z,)+tail
    for m in range(3):
        def step(z,a,next_fee):
            if z < m:
                return F()
            bit = 1<<(z%4)
            return F(z,128)*next_fee(a)+(0 if a&bit else F(1,24)*next_fee(a|bit))
        def trail(l,a):
            return step(l[0],a,lambda b: trail(l[1:],b)) if l else int(a in (6,9,15))
        @lru_cache(None)
        def replay(n,r,a):
            if n==0 or r==stop:
                return int(r==stop and a in (6,9,15))
            return sum(step(z,a,lambda b: replay(n-1,z,b)) for z in range(r+1,min(stop,r+2)+1))
        for n in range(6):
            for a in range(16):
                direct = sum(trail(l,a) for l in routes(0,n))
                assert direct==replay(n,0,a)
                count += 1
print(count, "flag recurrence comparisons checked")
