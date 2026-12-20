"""Check both top levels, predecessor bounds and the packed lookup convention."""
from incomplete_path_discount_check import certificate

count = 0
for q in range(4, 29):
    known, previous, rows, _ = certificate(q)
    assert known[46] == q and known[45] == 2*q and previous[45] == 3*q
    for table in known, previous:
        packed = sum(z << (16*(46-t)) for t, z in table.items())
        for t, z in table.items():
            assert packed // 65536**(46-t) % 4096 == z
    for t in range(1, 45):
        assert known[t] <= previous[t+1]
        assert q <= previous[t] <= known[t]+q
        assert t in rows
        count += 1
print(count, "site and predecessor rows checked")
