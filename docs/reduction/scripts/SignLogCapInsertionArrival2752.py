"""Check the oriented lists at the next root boundary and the reserve."""
for j in range(12250):
    for left in (True,False):
        k = 2*j + int(not left)
        peer = j if left else j+1
        after = (j+1,peer) if left else (peer,j+1)
        assert after == ((k+2)//2,(k+1)//2)
for n in (0,13,2**32):
    for reserve in (0,1,2**32):
        for i in (0,2570,2571):
            assert n+i+9761+reserve <= n+12332+reserve
print("24500 oriented updates and 27 reserve endpoints")
