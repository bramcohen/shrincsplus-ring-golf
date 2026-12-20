"""Check target prefix and final guard probabilities multiply to the full mass."""
from fractions import Fraction
from itertools import product
count = 0
for b in (36,40):
    total = 0
    for prefix in product(range(2), repeat=44-b):
        for guard in product(range(2),repeat=2):
            assert len(prefix+guard)==46-b
            mass = Fraction(1,2**len(prefix))*Fraction(1,4)
            assert mass == Fraction(1,2**(46-b))
            total += mass
            count += 1
    assert total == 1
print(count, "target mass splits")
