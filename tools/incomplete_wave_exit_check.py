"""Every ordinary departure ends at circular distance at most two."""
count = 0
for target in range(2049):
    for turn in (0, 1):
        for helper in (target, (target+1024+turn) % 2049, (target+1025-turn) % 2049):
            for b in (0, 1):
                delta = (2*helper+b-2*target-turn+1024) % 2049-1024
                assert abs(delta) <= 2
                count += 1
print(count, "ordinary exit offsets checked")
