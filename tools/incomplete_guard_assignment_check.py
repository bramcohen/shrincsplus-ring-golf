"""Check the first-contact and target factors across all guard lag vectors."""
from fractions import Fraction as F
from itertools import product

count = 0
for h in range(1,5):
    for lag in product((0,1),repeat=h):
        for a in range(7):
            p = F(1,4)
            for i in lag:
                p *= F(2**max(0,a-i),2048*2**(2-i))
            branches = 2**sum(lag)
            assert p <= branches*F(1,4)**(h+1)*F(2**a,2048)**h
            count += 1
print(count,"assignment envelopes")
