"""Check that only chosen actions and continued centers extend each release date."""
from itertools import product
count = 0
for j in range(4):
    for actions in product(range(3),repeat=j):
        for center in product(range(2),repeat=j+2):
            logs = {u+a for u,a in enumerate(actions) if a}
            seen = {0}
            for u in range(j+1):
                if u+1 in logs or u in seen and center[u]:
                    seen.add(u+1)
            stop = max(seen)
            assert stop<=j+1 and logs <= seen
            if stop:
                assert stop in logs or center[stop-1]
            if not stop:
                assert not center[0]
            count += 1
print(count, "last observed date checks")
