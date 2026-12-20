"""Check anchor timing for all retained tiers and both possible generations."""
count = 0
for b in (28, 32):
    for i in range(1, 5):
        for d in range(2, 9):
            delay = 0 if i+d <= 4 else 4
            for u in (d-1, d):
                assert b+delay <= b+i+u <= b+i+9
                count += 1
print(count, "repair timings checked")
