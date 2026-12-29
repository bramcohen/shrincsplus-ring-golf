"""Check the directory pointers and terminal update."""
frames = (0x101080, 0x1010c0)
for read in frames:
    for write in frames:
        addr = (read + 8) & ~7
        assert addr != (write + 4) & ~7
        assert addr < 0x104000
ends = [0x104000+4*i for i in range(128)]
for k in range(128):
    updated = ends[:]
    updated[k] = 0x800000-32+28
    assert len(set(updated)) == len(ends)
    assert [i for i in range(128) if updated[i]!=ends[i]] == [k]
print("4 frame orientations and 128 terminal updates")
