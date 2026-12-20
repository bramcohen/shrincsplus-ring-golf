"""Split a helper observation into a prescribed head, free turns and a fixed tail."""
count = 0
for gap in range(9, 18):
    for head in (0, 1, 1025, 2048):
        endpoint = 17
        for value in range((endpoint-(head << gap)) % 2049, 1 << gap, 2049):
            assert ((head << gap)+value) % 2049 == endpoint
            encoded = '1' + format(value, f"0{gap}b") + '00'
            assert int(encoded[1:-2], 2) == value
            count += 1
print(count, "matching middle words checked")
