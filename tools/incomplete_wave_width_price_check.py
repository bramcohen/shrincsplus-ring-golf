"""Two dyadic prices cover endpoints and interiors at each retained width."""
from fractions import Fraction

count = 0
for inner in (0, 1):
    for d in range(2+inner, 9):
        edge = 1+2**(d-2-inner)
        middle = 2**(d-1-inner)-1
        assert edge << (11-d) <= 2049
        assert middle << (10-d) <= 2049
        for age in range(9, 18):
            def cost(n, gap):
                return Fraction(((n << gap)+2048)//2049, 2**gap)
            total = cost(edge, age-d+1)
            if age > 9:
                total += cost(middle, age-d)
            assert total <= Fraction(3*2**d, 2048)
            count += 1
print(count, "grouped return widths checked")
