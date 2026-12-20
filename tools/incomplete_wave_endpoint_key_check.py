"""Move the canonical offset through the prescribed prefix before counting free turns."""
count = 0
for offset in range(2049):
    for length in range(5):
        for value in range(1 << length):
            position = offset
            for i in reversed(range(length)):
                position = (2*position+(value >> i & 1)) % 2049
            assert position == ((offset << length)+value) % 2049
            count += 1
print(count, "prefix endpoints checked")
