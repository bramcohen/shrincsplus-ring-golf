"""Recover both lists of marks from the anonymous route, split and helper order."""
from itertools import product

count = 0
for length in range(6):
    for labels in product(range(4), repeat=length):
        names = list(dict.fromkeys(labels))
        route = tuple((i, 2*i+1) for i in range(length))
        links = [names.index(y) for y in labels]
        marks = tuple(zip(route, labels))
        for split in range(length+1):
            full = tuple((z, names[l]) for z, l in zip(route, links))
            assert (full[:split], full[split:]) == (marks[:split], marks[split:])
            count += 1
print(count, "split layout reconstructions checked")
