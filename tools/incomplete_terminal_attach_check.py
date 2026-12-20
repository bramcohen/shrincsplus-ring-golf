"""Guard contributor sets preserve all fresh labels and choose only surviving centers."""
from itertools import product
count = 0
for n in range(7):
    for roles in product(range(4),repeat=n):
        survivors = {i for i,x in enumerate(roles) if x in (1,2)}
        chosen = {i for i,x in enumerate(roles) if x==2}
        fresh = {i for i,x in enumerate(roles) if x==3}
        if len(chosen)+len(fresh)>4:
            continue
        options = [(i in chosen, i in fresh) for i in sorted(chosen|fresh)]
        assert chosen<=survivors and survivors.isdisjoint(fresh)
        assert len(chosen)<=min(len(survivors),4-len(fresh))
        assert all(c!=f for c,f in options)
        count+=1
print(count,"eligible guard contributor selections")
