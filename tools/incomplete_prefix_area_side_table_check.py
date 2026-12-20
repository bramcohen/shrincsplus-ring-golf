"""Check scaled area comparisons with positive marker evaluation points."""
from fractions import Fraction as F
count = 0
for r in range(29):
    for x in (F(1,25), F(3,25), F(1,5)):
        for area in (F(0), F(1,4), F(1)):
            marker = F(1,2**r)
            cap = area*marker*x**r
            assert (cap/3+cap/2)/x**r <= area*marker
            count += 1
print(count, "area marker comparisons checked")
