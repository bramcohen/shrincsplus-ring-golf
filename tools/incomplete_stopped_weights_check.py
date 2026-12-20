"""Check selected actions survive arbitrary changes beyond the observed dates."""
from itertools import product

count = 0
for j in range(1,5):
    for actions in product(range(3),repeat=j):
        logs = [set(),set()]
        for t,a in enumerate(actions):
            if a == 2:
                logs[0].add(t+2)
                logs[1].add(t+2)
            else:
                logs[a].add(t+1)
        for center in product(range(2),repeat=j+1):
            stops = []
            for log in logs:
                seen = {0}
                for t in range(j+1):
                    if t+1 in log or t in seen and center[t]:
                        seen.add(t+1)
                stops.append(max(seen))
            for t,a in enumerate(actions):
                if a == 2:
                    assert min(stops)>=t+2
                else:
                    assert stops[a]>=t+1
                count += 1
print(count, "earlier selected witness comparisons checked")
