"""The date-44 quote covers both guard lags at the branch multiplicity."""
from fractions import Fraction as Q
from itertools import product

count = 0
for B, a, lag in product((36,40),range(9),range(2)):
    now = 2**max(a-(44-B),0)
    later = 2**max(a-(44-B+lag),0)
    for price in (lambda x:x, lambda x:Q(x,3)):
        assert Q(price(later),2**(2-lag)) <= Q(price(now)*2**lag,4)
        count += 1
print(count, "guard price comparisons")
