"""The earlier marker date and intervening length recover the later instant."""
count = 0
for b in (28, 32):
    for i in range(1, 5):
        j = b+i-1
        for lag in range(46-(b+4)):
            h = 4-i+lag
            if h < 9:
                continue
            for d in range(9):
                assert b+(j+1-b+d)+(h-d) == b+4+lag
                assert b+j+1-b+d <= 45
                count += 1
print(count, "marker return dates checked")
