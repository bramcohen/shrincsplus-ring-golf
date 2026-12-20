"""Choose one witness per realized draw and form a common finite family."""
from itertools import product
count = 0
for n in range(5):
    events = list(product(range(3),repeat=n))
    picks = {(i,x):((i+sum(x))%3,x[:2]) for i in range(4) for x in events if i+sum(x)>0}
    by_target = {t:{y for t0,y in picks.values() if t==t0} for t in range(3)}
    for (i,x),(t,y) in picks.items():
        assert y in by_target[t]
        count += 1
print(count, "common finite witnesses")
