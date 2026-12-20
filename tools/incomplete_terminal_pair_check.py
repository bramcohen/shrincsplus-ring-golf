"""Two independent words with a shared target inside each word."""
from itertools import product
from collections import Counter

for helpers in range(3):
    ranks = list(product(range(3),range(3),range(2)))
    def masks(xs):
        return tuple(int(y < xs[0]) for y in xs[1:])
    joint = Counter()
    for rows in product(ranks,repeat=helpers+1):
        u,v,w = zip(*rows)
        joint[masks(u),masks(v),w] += 1
    law = Counter(masks(xs) for xs in product(range(3),repeat=helpers+1))
    assert joint == Counter({(a,b,w):c*d for a,c in law.items() for b,d in law.items()
                             for w in product(range(2),repeat=helpers+1)})
print("all small joint laws for zero to two helpers")
