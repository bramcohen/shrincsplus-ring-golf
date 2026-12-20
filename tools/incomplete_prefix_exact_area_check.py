"""Check tilted area bonuses from the interval count and individual slot multiplicities."""
from fractions import Fraction as F
count = 0
for L in (1,4,11,16,32):
    for y in (0,1,729,2048-L):
        for j in range(11):
            k = 2**j//2
            for i in range(6):
                length = 2**(11+i-j)
                whole,rem = divmod(length,2049)
                slots = L*2**i+1
                start = ((2*k-1)*2**(10-j+i)-2**i*y-1024)%2049
                extra = (min(slots-start,rem) if start<slots else 0)+min(slots,max(0,start+rem-2049))
                ends = int((-start)%2049<rem)+int((slots-1-start)%2049<rem)+2*whole
                total = whole*slots+extra
                plain,edge = F(1,5),F(1,9)
                explicit = [whole+int((z-start)%2049<rem) for z in range(slots)]
                assert total == sum(explicit)
                assert ends == explicit[0]+explicit[-1]
                assert (total-ends)*plain+ends*edge == sum(explicit[1:-1])*plain+(explicit[0]+explicit[-1])*edge
                count += 1
print(count, "interval area checks")
