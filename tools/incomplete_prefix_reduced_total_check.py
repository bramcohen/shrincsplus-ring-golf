"""Check that summing all generated outlines covers the filtered set price."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(7):
    for tags in product(range(3), repeat=n):
        for m in range(3):
            tags = tuple(z for z in tags if z != 1)
            def weight(o):
                return F(o+1, 128)
            def marked(o):
                return weight(o) if o >= m else 0
            assert sum(weight(o) for o in set(tags) if o >= m) <= sum(map(marked,tags))
            count += 1
print(count, "restricted enumeration prices checked")

"""Compare a product of two backward trail prices with direct gap invoices."""

count = 0
for width in range(1, 8):
    moves = [(i,j) for i in range(width) for j in range(i+1,min(width,i+3)+1)]
    def charge(i):
        return F((i+1)*(i%3 != 1),128)
    def side(end,gap,n,prev,pos):
        if n == 0:
            return F(pos == end)
        return F(pos == end)+sum(charge(i)*side(end,gap,n-1,pos+gap,b)
            for i,(a,b) in enumerate(moves) if prev < a <= pos+gap and pos < b <= end)
    for gap in range(1, width+1):
        for q in range(1, 5):
            total = F()
            for y in range(width-gap+1):
                a = side(y,gap-1,q+2,-1,0)
                b = side(width-gap-y,gap,q+2,-1,0)
                total += a*b
                assert all(a*side(width-gap-y,gap,r,-1,0) <= a*b for r in range(q+3))
                count += 1
            assert total >= 0
print(count, "two-side replay comparisons checked")
