"""Check the latest occupied-generation stamp for both routes."""
count = 0
for t in range(2, 29):
    for length in range(1, 37):
        h = min(35-t, 10-(length-1).bit_length())
        for i in range(h):
            assert t+11+i <= 46 and i <= 9
            count += 1
print(count, "secondary stamps checked")
