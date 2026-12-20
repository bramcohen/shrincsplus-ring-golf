"""Summing over marked and unmarked subset choices cancels the local factorials."""
from math import comb, factorial

count=0
for h in range(29):
    for r in range(h+1):
        for m in range(h+1):
            for d in range(min(m,r)+1):
                if m-d>h-r:
                    continue
                local = factorial(d)*factorial(m-d)*factorial(r-d)*factorial(h-m-r+d)
                assert comb(r,d)*comb(h-r,m-d)*local == factorial(r)*factorial(h-r)
                count+=1
print(count,"admissible two-color splits")
