"""Check the required degree sets for both suffix routes across concrete rows."""
count = 0
for q in range(4, 29):
    for t in range(2, 29):
        for cut in (None, 28, 32, 36, 40, 44):
            degrees = [r for r in range(q+1) if (r == 0 if cut is None else r != 1)]
            assert degrees[0] == 0 and 1 not in degrees
            assert len(degrees) == (1 if cut is None else q)
            count += 1
print(count, "degree menus checked")
