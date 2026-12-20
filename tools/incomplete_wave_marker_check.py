"""Normalize marker positions allowing wraparound at late generations."""
count = 0
for i in range(1, 5):
    for target in range(1 << i):
        sibling = target ^ 1
        for d in range(9):
            width = 1 << d
            for x in range(width+1):
                y = x if target & 1 else width-x
                normal = (sibling*width + 1024+y) % 2049
                for start in (0, 1, 2048):
                    base = (((start << i)+sibling) % 2049)*width
                    site = base + 1024+x if target & 1 else base + width-1-1024-x
                    assert (site - (start << (i+d))) % 2049 == normal
                    count += 1
print(count, "marker coordinates checked")
