"""Check the scalar branch with zero allowance for every degree."""
from fractions import Fraction as F
count = 0
for q in range(4,29):
    for c in range(2,q+1):
        p = F(1,25)
        for m in range(4):
            scalar = sum((p+F(1,64))**i for i in range(m,q+1))
            cap = sum((p+F(1,32))**i for i in range(m,q+1))
            assert scalar <= cap
            for e in range(q+1-c):
                assert scalar + 0*p**e <= cap
                count += 1
print(count, "scalar invoice checks")
