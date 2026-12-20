"""Verify the chosen guard centers always lie among the ordinary labels."""
from itertools import product
count = 0
for n in range(6):
    for xs in product(range(6), repeat=n):
        first = {i for i,x in enumerate(xs) if x in (0,1)}
        new = {i for i,x in enumerate(xs) if x in (2,3)}
        live = {i for i,x in enumerate(xs) if x in (1,3)}
        for flags in product(range(2), repeat=len(live)):
            chosen = {i for i,q in zip(sorted(live),flags) if q}
            assert chosen <= first|new
            assert (first & chosen) <= live
            count += 1
print(count, "physical guard fits")
