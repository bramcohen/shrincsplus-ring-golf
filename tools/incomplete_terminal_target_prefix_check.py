"""Check guard bits have no effect on earlier positions or directions."""
from itertools import product

count = 0
for b in (36,40):
    for bits in product(range(2),repeat=46-b):
        prefix = bits[:-2]
        def path(xs):
            site = 0
            for bit in xs:
                yield site,bit
                site = (2*site+bit)%2049
        assert list(path(bits))[:-2] == list(path(prefix))
        count += 1
print(count, "target prefixes")
