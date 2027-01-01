"""Check exact writes at the last legal owner record and both heads."""

for base in (0x104000, 0x800000-32):
    q = (base+28) & ~7
    assert q == base+24
    for delta in (-64, -32, 0, 32, 64):
        for offset in (0, 8, 16):
            assert q != base+delta+offset
for slot in range(128):
    addr = 0x104000 + 4*slot
    assert 0x104000 <= addr & ~7 < 0x104200
for child in (0x101080, 0x1010c0):
    assert (child+4) & ~7 == child < 0x104000
print("30 tail inequalities, 128 head cells and 2 END stores")
