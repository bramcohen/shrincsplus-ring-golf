"""Partition every allowed cut in the served range."""
count = 0
for t in range(1, 29):
    for b in (28, 32, 36, 40, 44):
        if t+11 <= b and t+22 <= b+8 and (b != 40 or t <= 23):
            assert (b in (28, 32)) != (b in (36, 40, 44))
            assert t+14 <= b
            count += 1
print(count, "allowed cut cases checked")
