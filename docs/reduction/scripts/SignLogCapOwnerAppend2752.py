"""Exercise every insertion length in each orientation."""
for side in (0, 1):
    for size in range(256):
        arrays = [[(b, i) for i in range(size)] for b in range(2)]
        before = arrays[1-side].copy()
        current = (side, size)
        assert current not in arrays[side]
        arrays[side].append(current)
        assert arrays[1-side] == before
        assert len(arrays[side]) <= 256
        assert arrays[side][-1] == current
print("512 accepted extensions and opposite-bank checks")
