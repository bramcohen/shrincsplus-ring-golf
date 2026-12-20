"""Only late test bands can furnish late repair roles, including grouped endpoints."""
count = 0
for cut in (28, 32):
    for i in range(1, 5):
        for d in range(2, 9):
            if i+d <= 4:
                continue
            for lag in (d-1, d):
                assert 4 <= i+lag and cut+i+lag <= 45
                count += 1
print(count, "late band timings checked")
