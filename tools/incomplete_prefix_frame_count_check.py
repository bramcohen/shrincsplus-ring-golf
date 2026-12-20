"""Compare physical and oriented site counts for both orientations."""
count = 0
for reverse in (False,True):
    for j in range(11):
        for h in range(11):
            size = 2**(11+h-j)
            def mult(d):
                return size//2049+int(d%2049<size%2049)
            for base in (0,37,2048):
                def orient(i,x):
                    return (2**i*base-x+2**i-1 if reverse else x-2**i*base)%2049
                for x in (0,1,1024,2048):
                    for y in (0,1,1024,2048):
                        assert mult(y-size*x) == mult(orient(11+h,y)-size*orient(j,x))
                        count += 1
print(count, "frame count comparisons checked")
