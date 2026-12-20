"""Compare per-label and grouped repair charges."""
from fractions import Fraction
from math import prod

count = 0
for n in range(1, 10):
    for mask in range(1 << n):
        for sites in [1, 2, 3, 5, 9, 17, 33, 65, 129]:
            ret = Fraction(3 * sites, 2048)
            group = sites ** (n - mask.bit_count()) * ret ** mask.bit_count()
            assert group == prod(ret if mask >> i & 1 else sites for i in range(n))
            count += 1
for date in range(29, 37):
    assert Fraction(1, 2**(9-max(0, date-35))) == Fraction(1, 256 if date == 36 else 512)
print(count, "grouped charges and eight dates checked")
