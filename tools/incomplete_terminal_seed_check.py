"""Check factorial cancellation for fixed fresh names and any surviving subset."""
from fractions import Fraction as Q
from math import comb, factorial

count=0
for survivors in range(29):
    for m in range(min(4,28-survivors)+1):
        for marked in range(m+1):
            price = Q(3,5)**(m-marked)*Q(4,7)**marked
            lin = price*comb(m,marked)
            fee = lambda d: Q(6**m,(d+m+1)*factorial(m))
            physical = sum(comb(survivors,d)*price*factorial(m)*fee(d)
                           for d in range(min(survivors,4-m)+1))
            seed = lin * sum(comb(survivors,d)*fee(d)
                             for d in range(min(survivors,4-m)+1))
            assert physical == factorial(marked)*factorial(m-marked)*seed
            count+=1
print(count,"guard seed scalings")
