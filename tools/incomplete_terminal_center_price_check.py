"""Cancel the center ordering divisor for all marked counts through 28."""
from fractions import Fraction
from math import comb, factorial
count = 0
for n in range(29):
    for r in range(n+1):
        for a,b in [(0,0),(1,2),(Fraction(2,3),Fraction(3,4))]:
            local = a**(n-r)*b**r
            lin = Fraction(comb(n,r), factorial(n))*local
            assert local == factorial(r)*factorial(n-r)*lin
            count += 1
print(count, "center price cases")
