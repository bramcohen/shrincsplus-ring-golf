"""Check that changing later helper and target turns preserves earlier observations."""
from itertools import product

count = 0
for j in range(5):
    for prefix in product((0, 1), repeat=j+1):
        def record(tail):
            path = [19]
            for d in prefix+tail:
                path.append((2*path[-1]+d) % 2049)
            return [(path[i+1], (2*path[i]+1-d) % 2049) for i, d in enumerate(prefix)]
        for tail in product((0, 1), repeat=3):
            assert record(tail) == record(())
            count += 1
print(count, "prefix replay checks passed")
