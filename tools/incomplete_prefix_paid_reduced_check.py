"""Check all admissible generation cutoffs used by the gap-length rows."""
count = 0
for t in range(2, 29):
    for k in range(3):
        for q in range(4, 29):
            m = min(5,max(0,11-4-k-t))
            for cutoff in range(m+1):
                for i in range(11):
                    if 16*2**(k+t+i) >= 2048:
                        assert all(cutoff <= z for z in range(i,11))
                count += 1
print(count, "restricted row cutoffs checked")
