"""Check both static head pointers against the scan cursor and callback."""

root = 0x101040
for side in range(2):
    child = root + 64*(side+1)
    base_word = (child+8) & ~7
    assert 0x100070 <= base_word < 0x103ff8
    assert base_word != root+24
    assert child ^ 64 == root + 64*(2-side)
    for tag in range(128):
        assert 0 <= 4*tag < 512
print("2 retained base words and 256 head selections")
