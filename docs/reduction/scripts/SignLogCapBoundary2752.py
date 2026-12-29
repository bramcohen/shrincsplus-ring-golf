"""Check packed cursor clearing and index wrap boundaries."""

for idx in (0, 1, 24499, 24500, 2**32-2):
    for cursor in (0, 0x10401c, 2**32-1):
        word = (cursor << 32) + idx
        result = ((word & 0xffffffff) + 1) & 0xffffffff
        assert result == idx + 1 and result >> 32 == 0
assert ((2**32-1)+1) & 0xffffffff == 0
print("15 in-range updates and first excluded wrap")
