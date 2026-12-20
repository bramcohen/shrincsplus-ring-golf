"""Each earlier endpoint and interior belongs to its paid consecutive interval."""
count = 0
for inner in (0, 1):
    for d in range(2+inner, 9):
        start = inner << (d-1)
        stop = start + (1 << (d-1-inner))
        for z in range(start, stop+1):
            if z in (start, stop):
                x, first, length = z//2, start//2, 1+2**(d-2-inner)
            else:
                x, first, length = z, start+1, 2**(d-1-inner)-1
                assert x != 0
            assert first <= x < first+length
            count += 1
print(count, "endpoint and interior indices checked")
