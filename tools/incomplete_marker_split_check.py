"""Verify common powers and the two separate marker contributions."""
from fractions import Fraction as F

count = 0
for t in range(2, 29):
    for b in (28, 32, 36, 40, 44):
        if b < t+14 or (b == 40 and t > 23):
            continue
        a = max(0, t+22-b)
        late = max(0, b-(t+22))
        for lag in range(min(11, 46-b)):
            theta = F(1, 2**min(2, max(0, 11-(b+lag-(t+11)))))
            assert theta == F(1, 2**min(2, max(0, a-lag)))
            for j in range(10):
                label = 2**j-1
                actual = F(label, 2**max(0, b+lag-(t+22)))
                lag_rate = F(1, 2**max(0, lag-a))
                assert actual == label*lag_rate/2**late
                for r in (2, 3, 4, 7, 8, 28):
                    assert theta*actual**(r-1)*2**(late*(r-1)) == (
                        label**(r-1)*theta*lag_rate**(r-1))
                    count += 1
print(count, "marker powers")
