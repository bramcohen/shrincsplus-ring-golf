"""Map admissible paired returns injectively into choices of flagged spots."""
from itertools import product
from fractions import Fraction as F
from math import prod

count = 0
for n in range(7):
    flags = [i%4 for i in range(n)]
    for m in range(3):
        chosen = set()
        for bits in product(range(2),repeat=n):
            tags = [z for z,b in enumerate(bits) if b]
            fs = {flags[i] for i in tags}
            if len(fs)==len(tags) and sum(1<<z for z in fs) in (6,9,15):
                chosen.add(tuple(tags))
        def amount(tags):
            return prod(F(1+(i in tags),128) if i>=m else 0 for i in range(n))
        returns = {tuple(i for i in s if flags[i]>=2) for s in chosen}
        chosen_one = [min(s for s in chosen if tuple(i for i in s if flags[i]>=2)==r) for r in returns]
        assert len(set(chosen_one))==len(returns)
        assert sum(map(amount,chosen_one)) <= sum(map(amount,chosen))
        count += 1
print(count, "paired subset sums checked")
