"""Check both arrival and repair splits preserve the factorial budget."""
from collections import Counter
from itertools import product
from math import factorial

count = 0
for n in range(9):
    for r in range(n+1):
        totals = Counter()
        for labels in product(range(3), repeat=n):
            sizes = tuple(labels.count(i) for i in range(3))
            marks = tuple(labels[:r].count(i) for i in range(3))
            factor = 1
            for m, d in zip(sizes, marks):
                factor *= factorial(d) * factorial(m-d)
            totals[sizes, marks] += factor
        assert set(totals.values()) == {factorial(r)*factorial(n-r)}
        count += len(totals)
print(count, "pairs of marked splits")
