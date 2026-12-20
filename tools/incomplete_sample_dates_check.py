"""Replay observation dates on all samples agreeing through the last release."""
from itertools import product
count = 0
for i in range(5):
    for actions in product((0,1,2),repeat=i):
        logs = {t+x for t,x in enumerate(actions) if x}
        def seen(c):
            r = {0}
            for t in range(i+1):
                if t+1 in logs or t in r and c[t]:
                    r.add(t+1)
            return r
        for c in product((0,1), repeat=i+1):
            dates = seen(c)
            last = max(dates)
            for extra in product((0,1),repeat=max(0,i-last)):
                other = c[:last+1]+extra
                assert seen(other)==dates
                count += 1
print(count, "stop-date replay comparisons checked")
