"""Compare a combined ledger bill with conditional factors for each cut."""
from fractions import Fraction
from itertools import product

count = 0
for cut in (36,40):
    for a,b,c,d,e,f,g in product((0,1,Fraction(2,3)), repeat=7):
        before = a*b*(c*(d*e*(f*g))) if cut==36 else b*(d*e*(f*g))
        after = (a if cut==36 else 1)*d*(b*e)*(c if cut==36 else 1)*f*g
        assert before == after
        count += 1
print(count, "factored ledgers")
