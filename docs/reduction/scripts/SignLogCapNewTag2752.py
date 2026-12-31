"""Verify tag preservation and the need for the fresh link condition."""
for origin in range(0x110000, 0x110040, 8):
    for delta in (-64, -32, 0, 32, 64):
        new = origin + delta
        terminal = (origin+28) & ~7
        assert terminal not in (new, new+8, new+16)
        assert (terminal == new+24) == (delta == 0)
        for head in range(0x104000, 0x104200, 4):
            assert (head & ~7)+8 <= new
print("40 relative terminal placements, including 8 forbidden self-links")
