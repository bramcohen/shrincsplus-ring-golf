"""Check the finite differences for repair and guard charges."""
from math import comb, factorial
from incomplete_wave_seed_check import powers

positive = powers(0)
signed = powers(-1)
count = 0
for d in range(9):
    for h in range(29):
        for b in range(min(h, 4)+1):
            n = h-b
            rate = sum(comb(d, i)*signed[i][n] for i in range(d+1))
            assert rate == positive[d][n]
            assert comb(h, b)*factorial(n)*rate*factorial(b) == factorial(h)*positive[d][n]
            count += 1
print(count, "terminal repair transformations checked")
