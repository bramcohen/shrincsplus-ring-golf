"""Compare the interval start with the initial residue for every tile."""
count = 0
for j in range(11):
    for k in range(2**j+1):
        for i in range(11):
            for y in (0,1,2048):
                start = (2*k-1)*2**(10-j+i)-2**i*y-1024
                direct = (1024+k)*2**(11+i-j)-2**i*y-1024
                assert direct-start==2049*2**(10-j+i)
                count += 1
print(count, "interval starts checked")
