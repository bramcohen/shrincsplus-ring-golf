"""Verify full interior and half endpoint prices at all admissible depths."""
count = 0
for length in range(1, 37):
    for h in range(1, 11-(length-1).bit_length()):
        for i in range(h):
            top = length << i
            radius = 1 << (h-i-1)
            for x in range(top+1):
                start = max(0, (2*x-1)*radius)
                stop = min(length << h, (2*x+1)*radius)
                assert stop-start == (1 << (h-i-int(x == 0 or x == top)))
                count += 1
print(count, "clipped marker footprints checked")
