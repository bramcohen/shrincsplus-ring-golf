"""Compare each leg's product with the three grouped components."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for ret in [Fraction(1, 512), Fraction(1, 256)]:
    for row in product(range(5), repeat=5):
        ordinary = prod(Fraction(1, 2**j) for j, s in enumerate(row) if s in (1, 2))
        repair = 3**row.count(3) * (3*ret)**row.count(4)
        grouped = ordinary * repair * ret**row.count(2)
        assert grouped == prod((1, Fraction(1, 2**j), ret / 2**j, 3, 3*ret)[s]
                               for j, s in enumerate(row))
        count += 1
print(count, "leg products checked")
