"""A flipped final bit gives distinct sites over hops of at most eleven turns."""
for h in range(1, 12):
    for start in (0, 1, 1024, 2048):
        sites = {(start*2**h+(bits ^ 1)) % 2049 for bits in range(2**h)}
        assert len(sites) == 2**h
print(44, "sibling ranges checked")
