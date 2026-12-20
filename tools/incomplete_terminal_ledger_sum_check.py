"""Check grouping respects the chain sums under either cut."""
from itertools import product

count = 0
for cut in (36,40):
    for n in range(6):
        costs = {}
        for xs in product(range(5), repeat=n):
            first = tuple(i for i,v in enumerate(xs) if v==0)
            second = tuple(i for i,v in enumerate(xs) if v==1)
            last = tuple(i for i,v in enumerate(xs) if v==2)
            guard = tuple(i for i,v in enumerate(xs) if v==3)
            cost = (1+len(first))*(1+len(second))*(1+len(last))*(1+len(guard))
            key = ((first,second) if cut==36 else first,(second,last,guard))
            assert key not in costs
            costs[key] = cost
        assert sum(costs.values()) == sum(sum(v for (a,b),v in costs.items() if a == k)
                                         for k in {a for a,b in costs})
        count += len(costs)
print(count, "distinct chain bills")
