"""A centered lane surviving a miss must stay and lose the send comparison."""
from itertools import product
count = 0
for a,b,d,e in product(range(2),range(2),range(8),range(8)):
    direct = b!=a or (a==b and d<=e)
    if not direct:
        assert a==b and e<d
        count += 1
print(count, "central departures and rank losses checked")
