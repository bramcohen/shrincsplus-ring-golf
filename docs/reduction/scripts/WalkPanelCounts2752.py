"""Structural panel counts with an optional first-count cutoff."""
from math import comb


def shape(c, cutoff):
    if c>=cutoff:
        return (4,4*c+2)
    groups = targets = 0
    for d in range(4):
        for r in range(min(d+1,c//2)+1):
            groups += 2**(3-d)
            targets += (c+1-r)*2**(3-d)
    return groups,targets


def counts(cutoff):
    groups = targets = fees = 0
    for q in range(6,29):
        minimum = 2 if q<=7 else int(q<=19)
        for c in range(q-minimum+1):
            n = q-c-minimum
            g,t = shape(c,cutoff)
            groups += g
            targets += t
            fees += t*sum((1+(p>0))*comb(n-p+2,2) for p in range(min(n,25)+1))
    print(cutoff,groups,targets,fees)


if __name__ == "__main__":
    for cutoff in (29,7,6,5):
        counts(cutoff)
