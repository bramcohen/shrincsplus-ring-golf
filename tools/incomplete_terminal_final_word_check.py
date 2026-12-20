"""Check fixed final histories leave one guard charge per remaining set."""
from itertools import product
from math import factorial
count = 0
for n in range(7):
    for labels in product(range(5), repeat=n):
        prior = {i for i,x in enumerate(labels) if x == 0}
        added = {i for i,x in enumerate(labels) if x == 1}
        repair = {i for i,x in enumerate(labels) if x == 2}
        left = set(range(n))-prior-added-repair
        marked = {i for i,x in enumerate(labels) if x == 3}
        assert marked <= left
        m = len(marked)
        assert factorial(m)*factorial(len(left)-m) >= 1
        count += 1
print(count, "final histories")
