"""Compare the labeled center sum against the kernel with a continuation."""
from fractions import Fraction
from itertools import product
from math import factorial, comb

count = 0
for n in range(10):
    for r in range(n+1):
        direct = 0
        for flags in product(range(2), repeat=n):
            k, d = sum(flags), sum(flags[:r])
            direct += 2**(k-d)*3**d*factorial(r-d)*factorial(n-k-r+d)*(k+1)
            count += 1
        kernel = sum(Fraction(comb(k,d), factorial(k))*2**(k-d)*3**d*(k+1)
                     for k in range(n+1) for d in range(r+1)
                     if d <= k and r-d <= n-k)
        assert direct == kernel*factorial(r)*factorial(n-r)
print(count, "center assignments")
