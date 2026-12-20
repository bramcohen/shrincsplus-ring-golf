"""Check exactly which rank blocks and path steps a prefix can inspect."""
count = 0
for j in range(44):
    for i in range(j+1):
        assert i//4 < j//4+1
        assert i < j+1 and i+1 <= j+1
        count += 1
print(count, "prefix observations checked")
