"""The first-use bit charge against direction pairs times branch count."""
from fractions import Fraction as F
for t in range(2,29):
    a = max(t+22-44,0)
    for lag in (0,1):
        fee = F(2**max(11-max(44+lag-(t+11),0),0),2048*2**(2-lag))
        assert fee == F(2**max(a-lag,0)*2**lag,2048*4)
print("54 first-use charges")
