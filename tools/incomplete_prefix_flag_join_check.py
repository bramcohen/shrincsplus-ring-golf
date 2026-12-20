"""Check the two-stage flag recurrence with an arbitrary initial set."""
from itertools import product
from fractions import Fraction as F
count = 0
def run(u,a,f):
    if not u:
        return f(a)
    bit = 1<<u[0]
    return F(1,25)*run(u[1:],a,f)+(0 if a&bit else F(1,32)*run(u[1:],a|bit,f))
def finish(a):
    return int(a in (6,9,15))
tails = [(),(2,),(3,),(2,3),(0,1,2,3)]
for a in range(16):
    for u in product(range(4),repeat=2):
        assert sum(run(u+v,a,finish) for v in tails) == run(u,a,lambda b: sum(run(v,b,finish) for v in tails))
        count += 1
print(count, "flag join checks")
