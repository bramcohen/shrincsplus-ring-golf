"""Check the subset and cardinality rules for each pair of masks."""
for m in range(16):
    for n in range(16):
        joined = m | n << 4
        assert joined.bit_count() == m.bit_count() + n.bit_count()
        for a in range(256):
            assert (a & joined == a) == (a & 15 & m == a & 15 and a >> 4 & n == a >> 4)
print("65536 subset tests passed")
