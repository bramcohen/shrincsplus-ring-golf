"""At the second word only surviving first-word centers can start live."""
from itertools import product

count=0
for x in range(2049):
    for dirs in product(range(2),repeat=8):
        value=x
        activated=(x==0)
        for j,bit in enumerate(dirs):
            if j==4:
                assert (value==0)==survived
            dest=(2*value+bit)%2049
            if value and (dest in (0,1) or (2*value+1-bit)%2049==1):
                assert not activated
                activated=True
            if j==3:
                survived=dest==0
            value=dest
        count+=1
print(count,"two-word paths for the all-zero target")
