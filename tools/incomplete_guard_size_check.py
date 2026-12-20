"""Every essential guard owner has a private bit among the four bits."""
from itertools import combinations
count = 0
for h in range(1,7):
    for row in combinations(range(1,16),h):
        private = [next((b for b in (1,2,4,8) if m&b and
                         sum(bool(x&b) for x in row)==1),0) for m in row]
        if all(private):
            assert h <= 4 and len(set(private)) == h
            count += 1
print(count,"sets with private guard probes")
