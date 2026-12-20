"""Check the generation cutoff using the support width for every row."""
count = 0
for k in range(3):
    u = 16*2**k
    for j in range(44):
        t = j+1
        m = min(5, max(0, 11-(u.bit_length()-1)-t))
        for level in range(11):
            if u*2**(t+level) >= 2048:
                assert m <= level
                count += 1
print(count, "support cutoff comparisons checked")
