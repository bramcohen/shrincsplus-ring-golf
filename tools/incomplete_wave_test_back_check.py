"""Check the failure dates across the two waves."""

count = 0
for b in (28, 32):
    for i in range(1, 5):
        failure = b+i-1
        gap = 4-i
        assert b <= failure and failure+1+gap == b+4
        assert failure+1-b == i and failure+1 <= 36
        for inner in (False, True):
            if inner and i == 4:
                continue
            assert not inner or gap > 0
            count += 1
print(count, "test dates checked")
