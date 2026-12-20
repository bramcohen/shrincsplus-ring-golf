"""Check action logs and date uniqueness against a decoder using the latest observation."""
from itertools import product
count = 0
for j in range(4):
    for actions in product(range(3),repeat=j):
        for bits in product(range(2),repeat=j+1):
            for i in range(2):
                log = {u+1 for u,a in enumerate(actions) if a==i}
                log.update(u+2 for u,a in enumerate(actions) if a==2)
                stop = 0
                for t in range(j+1):
                    if (stop==t and bits[t]) or t+1 in log:
                        stop = t+1
                dates = {0}
                for t in range(j+1):
                    if t+1 in log or t in dates and bits[t]:
                        dates.add(t+1)
                assert stop==max(dates)
                count += 1
print(count, "selected action decodings checked")
