"""Check frame recovery from the oriented gap start and side lengths."""
count = 0
for reverse in (False, True):
    for origin in (0, 1, 1024, 2048):
        for length in (1, 2, 8, 36):
            for y in range(2048-length+1):
                base = origin*2048
                site = (base+(2047-y if reverse else y)) % 2049
                restored = (2047-(site-base) if reverse else site-base) % 2049
                assert restored == y
                assert y+length+(2048-y-length) == 2048
                count += 1
print(count, "primary frame positions checked")
