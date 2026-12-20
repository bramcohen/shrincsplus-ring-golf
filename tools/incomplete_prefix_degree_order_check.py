"""Check that reversing or splitting a route preserves the shifted coefficients."""
from fractions import Fraction as F
from itertools import permutations
def step(l, f, i):
    if not l:
        return f(i)
    return step(l[1:], f, i+1) + l[0]*step(l[1:], f, i)

count = 0
for n in range(5):
    for l in permutations(F(z,128) for z in range(n)):
        for e in range(n+2):
            def f(i):
                return int(i == e)
            val = step(l, f, 0)
            assert val == step(l[::-1], f, 0)
            for k in range(n+1):
                assert step(l[:k], lambda i: step(l[k:],f,i), 0) == val
                count += 1
print(count, "degree reorderings checked")
