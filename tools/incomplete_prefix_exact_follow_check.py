"""Compare exact oriented counts with the interval formula used for the area bonus."""
count = 0
for j in range(11):
    for h in range(11):
        n = 11+h-j
        length = 2**n
        for k in {0,1,2**j//2,2**j}:
            for y in (0,11,1024,2047):
                lo = (2*k-1)*2**(10-j)
                start = (lo*2**h-2**h*y-1024)%2049
                for z in (0,1,17,1024):
                    delta = (2**h*y+1024+z-length*(1024+k))%2049
                    assert delta == (z-start)%2049
                    hits = length//2049+int(delta < length%2049)
                    assert hits*2**min(11,n) <= length
                    count += 1
print(count, "exact follow comparisons checked")
