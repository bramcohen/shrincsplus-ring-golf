"""Ranks consumed by every skipped interval lie in the retained initial words."""
count = 0
for t in range(1, 45):
    for r in range(t+1, min(t+11, 44)+1):
        if (t-1)//4 < (r-1)//4:
            assert (t-1)//4+1 <= (r-1)//4
            for u in range(t, r):
                assert u//4 < (r-1)//4+1 <= 11
                count += 1
print(count, "retained rank indices checked")
