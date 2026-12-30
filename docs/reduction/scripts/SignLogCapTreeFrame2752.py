"""Verify the three-word footprint for every eight-byte residue."""

for residue in (0, 8, 16, 24):
    base = 0x104000 + residue
    entries = [base+32*j for j in range(256)]
    for x in entries:
        changed = (x+28) & ~7
        assert changed == x+24
        for y in entries:
            assert changed not in (y, y+8, y+16)
            assert all((y+i) & ~7 == y+16 for i in (16, 20))
print("262144 tail and payload comparisons")
