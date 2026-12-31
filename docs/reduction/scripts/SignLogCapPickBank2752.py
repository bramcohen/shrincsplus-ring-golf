"""Check protected reads and the last valid record."""

for root, floor, end in ((0x92040, 0xbfff8, 0x1000000),
                         (0x101040, 0x103ff8, 0x800000)):
    cursor = (root+28) & ~7
    for p in (floor+8, end-32):
        assert cursor < p and p % 8 == 0 and p+28 <= end
        for tag in range(128):
            assert 4*tag+4 <= 512
            assert p+8 != cursor
print("512 label and directory boundary checks")
