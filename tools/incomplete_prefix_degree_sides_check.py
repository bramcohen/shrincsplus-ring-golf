"""Check the two-sided recurrence after dropping length and overlap constraints."""
from fractions import Fraction as F
from itertools import product
count = 0
for q in range(1,5):
    choices = [u for n in range(q+1) for u in product(range(3),repeat=n)]
    def c(u,i):
        if not u:
            return int(i == e)
        return c(u[1:],i+1)+F(u[0],128)*c(u[1:],i)
    for e in range(q+1):
        exact = sum(c(u+v,0) for u in choices for v in choices
                    if len(u+v) <= q and len(set(u+v)) == len(u+v))
        from functools import lru_cache
        @lru_cache(None)
        def right(i):
            return sum(c(v,i) for v in choices)
        def left(u,i):
            if not u:
                return right(i)
            return left(u[1:],i+1)+F(u[0],128)*left(u[1:],i)
        assert exact <= sum(left(u,0) for u in choices)
        count += 1
print(count, "two-sided degree bounds checked")
