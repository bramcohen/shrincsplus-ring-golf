"""A departing run spends the forced prefix and can sum over every remaining bit."""
from itertools import product
from fractions import Fraction as Q
for w in (36,40):
    for j in range(5):
        for d in range(j,5):
            length = min(4,d+1)-j
            remaining = 46-w-j-length
            for fixed in product(range(2),repeat=length):
                words = {fixed+x for x in product(range(2),repeat=remaining)}
                assert sum(Q(1,2**len(x)) for x in words) == Q(1,2**length)
                if d==4:
                    assert remaining == 46-(w+4)
print("all prefix weights and surviving tail lengths")
