"""The sum over center patterns pays one uniform direction pair per label."""
from fractions import Fraction as F
from itertools import product

for h in range(5):
    for sites in product((0,512,513,1024,1025,1536,1537),repeat=h):
        total = 0
        for flags in product((False,True),repeat=h):
            if all(b==(x==0) for x,b in zip(sites,flags)):
                edges = h-sum(flags)
                total += 6**edges*F(1,6**edges*4**h)
        assert total == F(1,4**h)
print("2801 guard site patterns")
