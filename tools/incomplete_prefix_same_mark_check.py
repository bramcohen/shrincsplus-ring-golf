"""Verify uniqueness of a mark coordinate at a fixed level and site."""
count = 0
for h in range(11):
    for frame in (0, 1, 1024, 2048):
        for rev in (False, True):
            placed = {}
            for x in range(2**h+1):
                pos = 1024+x
                site = (2**h*frame+(2**h-1-pos if rev else pos))%2049
                assert site not in placed
                placed[site] = x
                count += 1
print(count, "mark coordinate comparisons checked")
