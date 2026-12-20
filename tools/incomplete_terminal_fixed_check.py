"""Check the range conditions for every permitted terminal cut and degree."""
from math import factorial
count = 0
for b in (36,40):
    for t in range(29):
        if t+11 > b or t+22 > b+8 or (b==40 and t>23):
            continue
        assert max(0,t+22-b) <= 8
        for h in range(29):
            for r in range(h+1):
                if r==1:
                    continue
                assert r==0 or 2<=r<=28
                assert factorial(r)*factorial(h-r) <= factorial(h)
                count += 1
print(count, "permitted terminal states")
