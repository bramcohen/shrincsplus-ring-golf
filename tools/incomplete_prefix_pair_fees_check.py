"""Check the separate source and return fees with the bonus only on the return."""
from fractions import Fraction as F
count = 0
for p in (F(3,1000),F(7,1000),F(11,1000)):
    for j in range(10):
        for d in range(2**(9-j)):
            charge = F(1,2**(10-j))
            fee = min(F(1,24),F(1,2**(1+d.bit_length())))
            for b in (F(0),F(1,256),F(1,4)):
                assert charge*(p+b) <= p*max(1,24*charge)*fee*(1+b/p)
                count += 1
print(count, "separate source and return fees checked")
