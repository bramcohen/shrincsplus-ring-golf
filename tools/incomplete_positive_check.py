"""Check the distribution of common factors over a finite positive fold."""
from fractions import Fraction as F

count = 0
for t in range(2, 29):
    for b in (28, 32, 36, 40, 44):
        if b < t+14 or (b == 40 and t > 23):
            continue
        for n in range(4, 29):
            target = F(t, t+1)
            history = F(n, n+2)
            projection = F(2049, 2048)
            word = F(1, 2**(46-b))
            def weight(i):
                return F(i+3, 4096)*(1+sum(F(j, 13) for j in range(2, i+1)))
            rank = lambda i: F(i+1, n+1)
            total = sum(target*projection*word*(history*weight(i))*rank(i) for i in range(1, n+1))
            assert total == target*history*projection*sum(
                word*weight(i)*rank(i) for i in range(1, n+1))
            count += 1
print(count, "positive sums")
