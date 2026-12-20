"""Check that the state and weight are independent of the arrival order."""
from itertools import permutations, product

count = 0
for n in range(6):
    for xs in product(range(3), repeat=n):
        for k in range(n+1):
            states = set()
            for order in permutations(range(k,n)):
                mask, live, marks, weight = 15, 0, 0, 5
                for i in (*range(k), *order):
                    tag = i >= k and i%2 == 0
                    mask &= (7, 14, 11)[xs[i]]
                    live += xs[i] == 0
                    marks += tag
                    weight *= 1 + tag + xs[i]
                states.add((mask, live, marks, weight))
                count += 1
            assert len(states) == 1
print(count, "order-independent traces")
