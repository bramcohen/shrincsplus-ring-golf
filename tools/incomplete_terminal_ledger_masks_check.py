"""Check products of independent mask averages, ignoring the first at cut 40."""
from fractions import Fraction
from itertools import product

count = 0
p = (Fraction(1,6),Fraction(2,6),Fraction(3,6))
for cut in (36,40):
    for x,y in product(range(3), repeat=2):
        for fee in (0,1,Fraction(5,3)):
            avg = sum(p[i]*p[j]*fee for i,j in product(range(3),repeat=2)
                      if (cut == 40 or i==x) and j==y)
            assert avg == (1 if cut == 40 else p[x])*p[y]*fee
            count += 1
print(count, "paired mask averages")
