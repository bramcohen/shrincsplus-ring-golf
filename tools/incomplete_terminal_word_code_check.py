"""Recover the incoming and arriving labeled choices for each fixed order."""
from itertools import product, permutations

count = 0
for k in range(4):
    for n in range(6):
        for order in permutations(range(n)):
            for choices in product(range(2), repeat=k+n):
                old = choices[:k]
                new = tuple((i%2, choices[k+i]) for i in order)
                recovered = list(old) + [None]*n
                for i, (tag, x) in zip(order, new):
                    assert tag == i%2
                    recovered[k+i] = x
                assert tuple(recovered) == choices
                count += 1
print(count, "labeled choices")
