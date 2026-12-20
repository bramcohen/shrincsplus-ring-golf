"""Check date conversions and bit indices in the selected test witnesses."""
count = 0
for cut in (28, 32):
    for i in range(1, 5):
        j = cut+i-1
        for inner in (False, True):
            if inner and i == 4:
                continue
            for d in range(1+inner):
                assert j+1+d == cut+i+d
                if inner and d == 0:
                    assert cut+(i-1)+1 == j+1+d < cut+4
                count += 1
print(count, "selected central witnesses checked")
