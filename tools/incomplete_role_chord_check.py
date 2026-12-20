"""Check the power chord after summing labelled contributions by owner set."""
from math import comb, factorial

for n in range(4, 29):
    for r in range(2, n+1):
        lo, hi = (4, 6) if r < 4 else (6, 7) if r < 8 else (7, 8)
        k = 8*(r-1)-r*lo
        m = r*(hi-lo)
        def total(e):
            return sum(comb(n-r, h-r)*factorial(r)*factorial(h-r)*
                       (1 + (h-r+1)*2**e) for h in range(r, n+1))
        assert total(8*(r-1))**m <= total(r*lo)**(m-k)*total(r*hi)**k
print("all 375 nonsingleton chords")
