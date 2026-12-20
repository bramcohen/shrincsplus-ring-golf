"""Check that primary frame and marker observations use only released dates."""
count = 0
for j in range(1, 28):
    t = j+1
    for i in range(11):
        for a in range(i+1):
            assert j < t <= t+a <= t+i < t+11 <= 46
            count += 1
print(count, "primary date comparisons checked")
