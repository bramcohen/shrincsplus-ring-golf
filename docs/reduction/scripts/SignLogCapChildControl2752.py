"""Check the protected footprint and the START/END halfword split."""
table = [0x28200+8192*k+8*j for k in range(12) for j in range(436)]
assert len(set(table)) == 5232 and max(table) == 0x3ef98
frames = (0x101080,0x1010c0)
for frame in frames:
    end = frame+4
    word = end & ~7
    assert word == frame
    assert frame % 4 == end % 4 == 0 and frame != end
    for pos in (0x101040+16,0x101040+24,*(f+16 for f in frames)):
        assert pos != word and pos < 0x104000
    for first in (0x104000,0x800000-32):
        for limit in (first+32,0x800000):
            initial = first | first << 32
            stored = (initial & 0xffffffff) | (limit << 32)
            assert stored & 0xffffffff == first
            assert stored >> 32 == limit
for lo, hi in ((0,0x1928),(0x28200,0x40000),(0x70000,0x80000),
               (0xff6000,0x1000000),(0x100000,0x100008),(0x100010,0x100018)):
    assert hi <= 0x104000 or 0x800000 <= lo
    assert all(not lo <= frame < hi for frame in frames)
print(len(table),"table addresses, 6 protected regions and 2 child frames")
