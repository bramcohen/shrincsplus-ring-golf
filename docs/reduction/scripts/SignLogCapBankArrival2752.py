"""Check insertion and traversal reserves separately from callbacks."""
peak = 0
for n in range(257):
    scan = 15 + 38*n + 18
    assert scan <= 9761
    peak = max(peak, scan+2571)
assert peak == 12332
print("257 scan sizes, peak combined reserve", peak)
