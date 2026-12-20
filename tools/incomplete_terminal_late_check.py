"""Refresh every earlier word and retain only the suffix at each cut."""
from itertools import product
for cut in (36,40):
    for x,y,z,w in product(product(range(2),repeat=4),repeat=4):
        def late(a,b):
            return a[:cut//4-8]+b[cut//4-8:]
        r,t = late(x,z),late(y,w)
        assert (r[-1],t[-1]) == (z[-1],w[-1])
        for j in range(cut//4,11):
            assert (t[j-8]<r[j-8]) == (w[j-8]<z[j-8])
print("131072 refreshed rank pairs")
