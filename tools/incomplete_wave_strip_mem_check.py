"""Compare the endpoint computed with and without wrapping the earlier interval."""
count = 0
for base in (0, 1024, 2048):
    for d in range(129):
        for m in range(18):
            for v in (0, 2**m-1):
                assert (((base+d) << m)+v) % 2049 == ((((base+d) % 2049) << m)+v) % 2049
                count += 1
print(count, "wrapped starts checked")
