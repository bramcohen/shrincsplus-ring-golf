"""Check the normalized source for both directions at each possible slot."""
count = 0
for i in range(4):
    for base in range(2049):
        for moves in range(1 << i):
            y = ((base << i) + moves) % 2049
            for bit in (0, 1):
                src = (y + 1024 + bit) % 2049
                assert (src - (base << i)) % 2049 == moves + 1024 + bit
                count += 1
print(count, "normalized sources checked")
