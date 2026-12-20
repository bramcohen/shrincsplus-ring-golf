"""Test the two frame orientations and the lifted reachability rate."""
from fractions import Fraction as F

count = 0
for rev in (False, True):
    for first in (0, 1024, 2048):
        for y in (0, 5, 2047):
            def site(frame, i, pos):
                return (2**i*frame+(2**i-1-pos if rev else pos))%2049
            second = site(first, 11, y)
            for i in range(11):
                for h in range(11):
                    for a in (0, 2**i):
                        for z in (0, 2**h):
                            n = 11+h-i
                            u = site(first, i, 1024+a)
                            v = site(second, h, 1024+z)
                            rem = (v-u*2**n)%2049
                            wraps = 2**n//2049+(rem < 2**n%2049)
                            step = (2**h*y+1024+z-(1024+a)*2**n)%2049
                            cap = F(step < 2**n, 2**min(11, n))
                            assert F(wraps, 2**n) <= cap
                            count += 1
print(count, "oriented reachability comparisons checked")
