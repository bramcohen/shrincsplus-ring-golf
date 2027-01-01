"""Check the low input cells read after lower-layer exhaustion."""

cells = [4320, 4328, 4336, 4344, 4352, 0x18f0]
assert all(q % 8 == 0 and q + 8 <= 0x18f8 for q in cells)
assert 0x18f8 < 0x92040 + 24 == 0x92058
assert 0x92058 + 8 < 0xbfff8
print("6 low cells separated from the root and directories")
