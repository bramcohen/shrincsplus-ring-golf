"""Check membership of flipped endpoints in each wrapped local interval."""
count = 0
for h in range(1, 12):
    for s in (0, 1, 1024, 2048):
        for i in range(2**h):
            y = (s*2**h+(i ^ 1)) % 2049
            assert (y-s*2**h) % 2049 < 2**h
            count += 1
print(count, "local sibling memberships checked")
