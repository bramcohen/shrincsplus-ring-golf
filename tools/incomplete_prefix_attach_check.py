"""Check combining fixed-frame targets and repeated helper observations."""
from itertools import product

count = 0
for frame, same, prior, visits in product(range(2), range(2), range(2), product(range(2), repeat=3)):
    target = frame == same
    required = [(0, visits[0]), (1, visits[1]), (0, visits[2])]
    helpers = [all(visits[j] == v for j, (i, v) in enumerate(required) if i == a)
               for a in range(2)]
    assert (target and prior and all(helpers)) == (target and prior)
    count += 1
print(count, "attached histories checked")
