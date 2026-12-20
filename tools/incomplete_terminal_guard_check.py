"""Every indispensable non-survivor appears among the four contributors."""
from itertools import combinations

count = 0
for h in range(1,6):
    for row in combinations(range(1,16),h):
        choices = [next((j for j,m in enumerate(row) if m & bit),None) for bit in (1,2,4,8)]
        if None in choices:
            continue
        required = {j for j,m in enumerate(row) if any(m&bit and all(
            not v&bit for k,v in enumerate(row) if k!=j) for bit in (1,2,4,8))}
        assert required <= set(choices) and len(set(choices)) <= 4
        count += 1
print(count,"guard covers")
