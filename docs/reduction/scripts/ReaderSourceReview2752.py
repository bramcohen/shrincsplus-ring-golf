"""Exact finite test of the source identities with coalesced selector atoms."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm

f = F(1, 2**128)
# Two live leaves over one key, a third over another and an unusable leaf.
p = (F(1, 6), F(1, 3), F(1, 4), F(1, 4))
key = (0, 0, 1, 2)
mass = [sum(v for z, v in enumerate(p) if key[z] == k) for k in range(4)]
selector = Counter((0, 0, 1))
tags = {(z, i): p[z]*n/3 for z in range(3) for i, n in selector.items()}
eps = mass[2]
assert sum(tags.values()) == 1-eps
amount = [F(0), F(0), F(1), F(0)]
rest = F(0)
atoms = {}
pay = {}
for b, weight in tags.items():
    z, i = b
    for k, mk in enumerate(mass):
        xi = weight/mk if k == key[z] else F(0)
        assert mk*xi == (weight if k == key[z] else 0)
    avg = F(0)
    for r, h, d in product(range(2), range(2), range(4)):
        # Nonuniform options. The original tape is independent of the selector.
        prob = F(1+h, 3)/8
        fee = (1+i+z+h)*f
        signal, hit1, hit2 = r == 0, d < 2, d == i
        suffix = fee + int(signal or hit1 or hit2)
        avg += prob*(4*f + suffix)
        rest += weight*prob*suffix
        atoms[b, r, h, d] = weight*prob
        pay[b, r, h, d] = suffix
    amount[key[z]] += weight*avg/mass[key[z]]
atoms[None] = eps
pay[None] = 0
size = lcm(*(v.denominator for v in atoms.values()))
copies = {x: int(size*v) for x, v in atoms.items()}
assert sum(copies.values()) == size
assert all(F(copies[x], size) == v for x, v in atoms.items())
assert sum(copies[x]*pay[x] for x in copies)/size == rest
assert sum(m*a for m, a in zip(mass, amount, strict=True)) == eps+4*f*(1-eps)+rest
# If the atom's start is kept inside the tag, one loses the product law.
x = ((0, 0), 0, 0, 0)
refined_weight = tags[x[0]]/2
assert atoms[x] > refined_weight*F(1, 24)
print(size, "copies,", len(tags), "tags, exact source and amount identities")
