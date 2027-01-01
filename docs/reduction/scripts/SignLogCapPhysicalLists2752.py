"""Exercise each row modulus with both sides of the overflow threshold."""

for modulus in (128, 124, 78, 90):
    for residue in range(modulus):
        for count in (256, 257):
            labels = [(i % 131)*2**120 + modulus*i + residue for i in range(count)]
            tags = [x % 2**120 % modulus for x in labels]
            assert all(t == residue and t < 128 for t in tags)
            assert len(set(labels)) == count
            assert (tags.count(residue) <= 256) == (count == 256)
print("840 full and overflowing bucket cases")
