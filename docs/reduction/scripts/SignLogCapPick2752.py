"""Check all root parities and byte displacements."""

for root in (0x92040, 0x101040):
    for step in range(24500):
        draw = root + 64 + ((step & 1) << 6)
        other = root + 64 + (((step & 1) << 6) ^ 64)
        assert draw ^ 64 == other
        assert {draw, other} == {root+64, root+128}
        assert (root+28) & ~7 < min(draw, other)
        assert (step >> 1) << 5 == 32*(step//2) < 2**32
print("49000 child frame and record selections")
