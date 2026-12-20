"""Count distinct ledgers after removing roles outside the repair rows."""
from itertools import product
count = 0
for cut in (36,40):
    for n in range(5):
        for labels in product(range(5),repeat=n):
            ledgers = set()
            rows = {i for i,v in enumerate(labels) if v==3 or (cut==36 and v==1)}
            for bits in product(range(2),repeat=n):
                ledgers.add((labels,tuple(bits[i] for i in sorted(rows))))
                count += 1
            assert len(ledgers)==2**len(rows)
print(count, "labeled records")
