"""Replay a selected visit, send or pair from the observed site and digit prefixes."""
from itertools import product
count = 0
for j in range(5):
    for t in range(j+1):
        for kind in ("visit","send","pair"):
            release = t+1+(kind=="pair")
            for sites in product(range(2),repeat=j+2):
                for rank in range(3):
                    if kind=="send" and rank<1:
                        continue
                    for tail in product(range(2),repeat=max(0,len(sites)-release)):
                        sample = sites[:release]+tail
                        assert sample[t]==sites[t]
                        if kind=="pair":
                            assert sample[t+1]==sites[t+1]
                        count += 1
print(count, "observed action checks")
