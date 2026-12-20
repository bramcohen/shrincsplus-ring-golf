"""Compare expanded and grouped charges for all subsets of four spots."""
from fractions import Fraction as F
from itertools import combinations, permutations

count = 0
for q in range(5):
    for r in range(q+1):
        expanded = grouped = 0
        for n in range(5):
            for s in combinations(range(4), n):
                def product(xs):
                    out = 1
                    for x in xs:
                        out *= x
                    return out
                pay = F(7, 11)**n
                marks = sum(product(z+1 for z in b) for b in combinations(s, r))
                col = 0
                for a in permutations(range(q), n):
                    charge = product(F(i+z+1, 11) for i, z in zip(a, s))
                    expanded += F(3, 5)*pay*charge*marks
                    col += charge
                grouped += pay*col*marks
        assert expanded == F(3, 5)*grouped
        count += 1
print(count, "grouped assignment bills checked")
