"""Check the path inequality from stored tails for every served starting level."""
from fractions import Fraction
from incomplete_path_discount_check import levels, stored

count = 0
send = stored("SD")
for q in range(4, 29):
    span = levels(q)
    rates = stored("PL"+str(q))
    for t in range(1, 45):
        w = 2**(46-t)
        direct = Fraction(34070*q*((w+2048)//2049), 65025*w)
        steps = [(q*send[r-1]+span(r, 2**(r-t)))*rates[r-1]/2**(r-t)
                 for r in range(t+1, min(44, t+11)+1) if (r-1)//4 > (t-1)//4]
        assert min([direct]+steps) <= rates[t-1]
        count += 1
print(count, "conditional path bounds checked")
