"""A fixed starting and ending offset determines up to eleven intervening turns."""
count = 0
for m in range(12):
    for start in (0, 1, 1024, 2048):
        ends = {((start << m)+v) % 2049 for v in range(1 << m)}
        assert len(ends) == 1 << m
        count += len(ends)
print(count, "encoded trajectories checked")
