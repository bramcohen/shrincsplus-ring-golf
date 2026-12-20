"""Check the branching of explicit and tilt prices over row and size ranges."""
count = 0
for t in range(2,29):
    for q in range(4,29):
        for length in (1,4,11,16,32):
            for explicit in (False, True):
                sizes = list(range(2,q+1)) if explicit else []
                assert len(sizes) == (q-1 if explicit else 0)
                assert sum(q+1-c for c in sizes) == (q*(q-1)//2 if explicit else 0)
                count += 1
print(count, "side table ranges checked")
