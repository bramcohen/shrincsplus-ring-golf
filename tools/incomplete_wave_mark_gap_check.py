"""Check short marker-to-band coincidences by intersecting reachable intervals."""
count = 0
for d in range(9):
    for x in range((1 << d)+1):
        for h in range(10):
            if h >= d:
                start = ((1024+x) << (h-d)) % 2049
                possible = any((y-start) % 2049 < 1 << (h-d)
                               for y in range(1024+(1 << h), 1025+(2 << h)))
            else:
                possible = any(((1024+x)-(y << (d-h))) % 2049 < 1 << (d-h)
                               for y in range(1024+(1 << h), 1025+(2 << h)))
            assert not possible or (h == d and x == 1 << d) or (h == 9 and x == 0)
            count += 1
print(count, "short marker gaps checked")
