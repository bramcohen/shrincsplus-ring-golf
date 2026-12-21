"""Compare maximum tile widths and two-side travel limits with the grid."""
for m in range(11):
    width = 1 << (11-m)
    maximum = 0
    for i in range(m, 11):
        for x in range((1 << i)+1):
            left = max(0, (2*x-1) << (10-i))
            right = min(2048, (2*x+1) << (10-i))
            maximum = max(maximum, right-left)
            assert right-left <= width
            assert (2048-left)-(2048-right) <= width
    if m:
        assert maximum == width

for q in range(4, 9):
    length = 5
    width = 64
    for y in range(2049-length):
        assert (q+2)*(width+length-1) < y or (q+2)*(width+length) < 2048-y-length
print("11 width bounds and 10220 pairs of distance limits passed")
