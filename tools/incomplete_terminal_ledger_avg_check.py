"""Check factoring two comparison draws and an independent guard average."""
from fractions import Fraction
from itertools import product
count = 0
for cut in (36,40):
    for a,b in product(range(4), repeat=2):
        for guard in product(range(3), repeat=4):
            mean = Fraction(sum(guard[z] for i,j,z in product(range(4),repeat=3)
                                if (cut==40 or i==a) and j==b),64)
            assert mean == (1 if cut==40 else Fraction(1,4))*Fraction(1,4)*Fraction(sum(guard),4)
            count += 1
print(count, "independent guard averages")
