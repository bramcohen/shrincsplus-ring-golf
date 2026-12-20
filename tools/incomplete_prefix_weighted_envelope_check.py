"""Compare a weighted tilt with its independent site envelope."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def roll(ys, sites):
    if not ys:
        return p**len(sites)
    return roll(ys[1:], sites) + sum(
        rate(ys[0], z)*roll(ys[1:], sites-{z}) for z in sites)


def rate(i, z):
    return F(i+1+z, 128)


p = F(1, 25)
count = 0
for n in range(5):
    s = set(range(n))
    for d in range(4):
        ys = list(range(d))
        for w in (F(), F(1, 8)):
            for r in range(4):
                x = F(1, 5)
                def delta(z):
                    return F(z+1, 5)
                def marked(z):
                    return delta(z)*(1+x*(z+1))
                total = F()
                for a in range(n+1):
                    for b in combinations(s, a):
                        marks = sum(prod(z+1 for z in m) for m in combinations(b, r))
                        total += roll(ys, set(b))*prod(delta(z) for z in b)*marks
                base = prod(1+p*marked(z) for z in s)
                bumps = prod(1+sum(rate(i,z)*marked(z)/(1+p*marked(z)) for z in s) for i in ys)
                assert w*x**r*total <= w*base*bumps
                count += 1
print(count, "weighted tilt comparisons checked")
