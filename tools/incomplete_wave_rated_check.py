"""Mask tests use selected slots and reserve inner checks for good runs."""
count = 0
for m in range(16):
    for good in (False, True):
        failures = [j for j in range(4) if m >> j & 1]
        for j in failures:
            for inner in (False, True):
                i = j+1
                if inner and not (good and i < 4):
                    continue
                assert 1 <= i <= 4 and i-1 in failures
                assert not inner or (good and i < 4)
                count += 1
print(count, "eligible masks and slots checked")
