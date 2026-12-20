"""Factor out the uniform owner-site denominator before summing roles."""
from fractions import Fraction as Q

count = 0
for B in (36,40):
    for t in range(2,29):
        if t+22>B+8 or (B==40 and t>23):
            continue
        a = max(t+22-B,0)
        for lag in range(46-B):
            length = 46-B-lag
            fee = Q(2**max(11-(B+lag-(t+11)),0),2048*2**length)
            for multiplier in (1,Q(7,9)):
                assert fee*multiplier == Q(2**max(a-lag,0),2**length)*multiplier/2048
                count += 1
print(count, "terminal fee identities")
