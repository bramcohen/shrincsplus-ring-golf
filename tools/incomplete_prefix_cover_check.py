"""Compare the required initial rank words with every eligible cut."""
count = 0
for t in range(2, 29):
    used = (t-1)//4+1
    for b in (28, 32, 36, 40, 44):
        if t+14 <= b and (b != 40 or t <= 23):
            assert used <= b//4
            count += 1
print(count, "prefix exposure cases checked")
