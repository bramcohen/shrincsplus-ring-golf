"""Check the retained owner regions for a bucket scan."""

keep = [(0, 0x18f8), (0x1900, 0x1928), (0x70000, 0x100000), (0x104000, 2**64)]
writes = [(0x18f8, 0x1900), (0x2008, 0x2010), (0x4000, 0x4060),
          (0x42000, 0x420a8), (0x100010, 0x100070), (0x101058, 0x101060)]
for a, b in keep:
    for c, d in writes:
        assert b <= c or d <= a
print("24 interval comparisons")
