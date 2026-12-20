"""Compare projection to elementary intervals on both sides of the gap."""
count = 0
for i in range(11):
    width = 2**(10-i)
    for x in range(2**i+1):
        l = max(0,(2*x-1)*width)
        r = min(2048,(2*x+1)*width)
        assert 0 <= l < r <= 2048
        for gap in (1, 3, 8, 36):
            for y in (0, 2, 1024, 2048-gap):
                assert (r <= y) == (2048-r >= 2048-y)
                assert (l >= y+gap) == (2048-l <= 2048-y-gap)
                count += 1
print(count, "primary interval comparisons checked")
