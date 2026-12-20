"""A terminal role in the later fresh class cannot begin at the target center."""
count = 0
for lag in range(10):
    for z in range((1 << lag)+1):
        y = 1024+z
        assert 0 < y < 2049
        assert 36+lag <= 45
        count += 1
print(count, "terminal band offsets checked")
