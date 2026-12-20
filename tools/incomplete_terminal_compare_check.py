"""Compare all physical rank pairs with the weighted mask counts."""
from collections import Counter
from itertools import product

for cap, radix in ((7, 2025), (8, 1445)):
    words = [w for w in product(range(cap+1), repeat=4) if sum(w)==12]
    n = len(words)
    expanded = [w for i,w in enumerate(words)
                for _ in range(i*radix//n,(i+1)*radix//n)]
    def mask(x,y):
        return sum((b<a)<<j for j,(a,b) in enumerate(zip(x,y)))
    total = Counter()
    for i,x in enumerate(words):
        observed = Counter(mask(x,y) for y in expanded)
        expected = Counter()
        for k,y in enumerate(words):
            expected[mask(x,y)] += (k+1)*radix//n-k*radix//n
        assert observed == expected
        for m,c in observed.items():
            total[m] += c*((i+1)*radix//n-i*radix//n)
    assert sum(total.values()) == radix**2
    print(radix**2, "physical rank pairs")
