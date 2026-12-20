"""Check left/right flag composition when the combined length limit is removed."""
from fractions import Fraction as F
from itertools import product
count = 0
def walk(l,a,finish):
    if not l:
        return finish(a)
    bit = 1<<l[0]
    return F(1,25)*walk(l[1:],a,finish)+(0 if a&bit else F(1,32)*walk(l[1:],a|bit,finish))
def pay(a):
    return int(a in (6,9,15))
for q in range(1,5):
    left = [u for n in range(q+1) for u in product((0,2),repeat=n)]
    right = [v for n in range(q+1) for v in product((1,3),repeat=n)]
    exact = sum(walk(u+v,0,pay) for u in left for v in right if len(u+v)<=q)
    full = [sum(walk(v,a,pay) for v in right) for a in range(16)]
    assert exact <= sum(walk(u,0,lambda a: full[a]) for u in left)
    count += 1
print(count, "two-side flag comparisons checked")
