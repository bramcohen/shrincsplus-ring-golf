"""Index a repair by its exact name set even when the ambient set has extra names."""
from itertools import permutations

count=0
for n in range(1,6):
    for m in range(1,n+1):
        for xs in permutations(range(n),m):
            labels=sorted(xs)
            order=[labels.index(i) for i in xs]
            assert sorted(order)==list(range(m))
            for marks in range(2**n):
                tag={i for i in range(n) if marks>>i&1}
                J={i for i,k in enumerate(xs) if k in tag}
                assert {labels[order[i]] for i in J}==set(xs)&tag
                count+=1
print(count,"named layout encodings")
