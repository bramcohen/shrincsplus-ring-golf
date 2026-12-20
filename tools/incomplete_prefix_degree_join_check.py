"""Compare all concatenations with a left recurrence using right terminal values."""
from fractions import Fraction as F
from itertools import product
count = 0
for m in range(3):
    def cost(l,f,i):
        if not l:
            return f(i)
        if l[0] < m:
            return F()
        return cost(l[1:],f,i+1)+F(l[0],64)*cost(l[1:],f,i)
    for n in range(4):
        right = list(product(range(3),repeat=n))
        for e in range(5):
            def f(i):
                return int(i == e)
            def bound(i):
                return sum(cost(v,f,i) for v in right)
            for u in product(range(3),repeat=2):
                assert sum(cost(u+v,f,0) for v in right) == cost(u,bound,0)
                count += 1
print(count, "degree join comparisons checked")
