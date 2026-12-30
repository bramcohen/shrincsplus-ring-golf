"""Check every prefix update, including the final right return."""
for k in range(24500):
    before = [(k+1)//2, k//2]
    after = [(k+2)//2, (k+1)//2]
    chosen = k % 2
    assert before[chosen] == k//2
    before[chosen] += 1
    assert before == after
    assert sum(after) == k+1
print("24500 alternating prefix updates")
