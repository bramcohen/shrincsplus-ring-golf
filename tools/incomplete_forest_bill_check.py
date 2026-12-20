"""Check the two run-level factors, retaining repeated marker entries."""
from fractions import Fraction as F

for n in range(4,29):
    for c in range(2,n+1):
        p = F(n+1,c+1)
        xs = [F(i%3+1,n+1) for i in range(c+2)]
        assert sum(2*p*x for x in xs) == 2*(p*sum(xs))
        area = F(c+1,n)
        assert (2*p*area)*xs[0] == 2*(p*area*xs[0])
print("375 forest and area bills")
