"""Check area coverage after weighting overlapping primary events."""
from fractions import Fraction as F
from itertools import product

count = 0
for prices in product((0, F(1, 3), F(2, 3), 1), repeat=3):
    for events in product((0, 1), repeat=3):
        if sum(w*e for w, e in zip(prices, events)) < 1:
            continue
        for degree in (0, 2, 3):
            total = bound = coverage = 0
            for i, (w, event) in enumerate(zip(prices, events)):
                mass = F(i+1, 5)
                charges = [F(j+1, 6) for j in range(3)]
                coverage += w*event*sum(charges)
                total += w*sum(mass*x*(1+j)**degree for j, x in enumerate(charges))
                bound += w*mass*sum(x*(1+j)**degree for j, x in enumerate(charges))
            assert coverage >= 1 and total == bound
            count += 1
print(count, "area compositions checked")
