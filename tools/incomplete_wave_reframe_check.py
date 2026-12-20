"""Move a later observed position into an earlier target frame."""
count = 0
for b in (28, 32):
    for c in (32, 36):
        if b >= c:
            continue
        for lag in range(46-c):
            for turns in range(1 << (c-b)):
                for origin in (0, 1, 2048):
                    target = ((origin << (c-b)) + turns) % 2049
                    for site in (0, 1024, 2048):
                        later = (site - (target << lag)) % 2049
                        assert (later + (turns << lag)) % 2049 == (site - (origin << (c-b+lag))) % 2049
                        count += 1
print(count, "frame changes checked")
