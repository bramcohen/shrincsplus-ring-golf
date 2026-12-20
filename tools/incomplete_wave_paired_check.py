"""After removing single uses only repeated labels remain."""
from itertools import product

count = 0
for cut in (28, 32):
    for a, b, t in product(range(3), range(3), (False, True)):
        if cut == 32 and a:
            continue
        paired = bool((a and (b or t)) or (b and t))
        assert paired == (sum(map(bool, (a, b, t))) >= 2)
        if (a == 2 or b == 2) and not paired:
            assert not t and bool(a) != bool(b)
        count += 1
print(count, "membership patterns checked")
