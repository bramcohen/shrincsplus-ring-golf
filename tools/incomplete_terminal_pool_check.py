"""Fixed center sets versus the six-site noncenter guard law."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod

cases = 0
for n in range(5):
    for flags in product((False,True),repeat=n):
        m = flags.count(False)
        choices = prod(4 if center else 24 for center in flags)
        weight = prod(Q(1 if center else 6,4*(1 if center else 6)) for center in flags)
        assert weight == Q(1,4)**n
        assert choices*weight/factorial(m) == Q(6**m,factorial(m))
        cases += 1
print(cases, "guard partitions")
