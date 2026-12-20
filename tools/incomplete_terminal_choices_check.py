"""Each arrival specifies one bit. Initial centers have all bits free."""
from fractions import Fraction
from itertools import product

for cut in (36, 40):
    for j in range(cut, 44):
        for c in range(2):
            roles = set()
            for offset, bit in ((1024+c,1-c), (1025-c,c), (1025-c,1-c)):
                menu = {(j-cut, offset, (bit,)+tail)
                        for tail in product(range(2), repeat=45-j)}
                assert roles.isdisjoint(menu)
                roles.update(menu)
                assert sum(Fraction(1, 2**len(a)) for _, _, a in menu) == Fraction(1, 2)
    centers = list(product(range(2), repeat=46-cut))
    assert sum(Fraction(1, 2**len(a)) for a in centers) == 1
print("72 arrival menus and 2 center menus")
