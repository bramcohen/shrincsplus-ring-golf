"""Count fixed target words before averaging a helper-dependent site test."""
from fractions import Fraction as F

count = 0
for h in range(1, 15):
    size = 1 << h
    for w in (0, 1, 3):
        total = bound = 0
        for helper in range(7):
            for y in range(2049):
                hits = (size+2048-y)//2049
                test = (helper*y + 9*y + h) % 17 < 5
                if test:
                    total += hits
                    bound += 1
                count += 1
        assert F(total, size << w) <= F(bound, 1 << (min(11, h)+w))
print(count, "site, word length and helper checks")

for total in (0, 1, 2048, 2049):
    assert F(total, 2049) <= F(total, 2048)
