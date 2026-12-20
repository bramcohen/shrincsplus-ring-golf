"""Compare bonuses based on exact and uniform residue bounds."""
from fractions import Fraction as F

count = 0
p = F(1,25)
for j in range(11):
    for k in {0,1,2**j//2,2**j}:
        for y in (0,11,1024,2047):
            exact = upper = F(1)
            for i in range(8):
                length = 2**(11+i-j)
                for z in range(9):
                    offset = (2**i*y+1024+z-length*(1024+k))%2049
                    hits = length//2049+int(offset < length%2049)
                    weight = F(z+1,16)
                    bonus = weight/(1+p*weight)
                    exact += F(hits,length)*bonus
                    if hits:
                        upper += F(1,min(2048,length))*bonus
            assert 1 <= exact <= upper
            count += 1
print(count, "weighted area comparisons checked")
