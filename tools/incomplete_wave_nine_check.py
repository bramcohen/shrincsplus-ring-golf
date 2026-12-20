"""A departure within two sites needs at least nine further turns to hit a later band."""
count = 0
for gap in range(9):
    offsets = {(delta*(1 << gap)+x) % 2049
               for delta in range(-2, 3) for x in range(1-(1 << gap), 1 << gap)}
    for lag in range(gap+1):
        band = {z % 2049 for z in range(1025-(1 << lag), 1025+(1 << lag))}
        assert offsets.isdisjoint(band)
        count += 1
print(count, "short return gaps excluded")
