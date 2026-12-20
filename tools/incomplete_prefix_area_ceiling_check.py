"""Compare the physical marked area cost with the latest-spot ceiling."""
from fractions import Fraction as F
from math import prod

count = 0
for n in range(6):
    for d in range(6):
        for p in (F(), F(1, 25)):
            for x in (F(1, 25), F(1, 5)):
                def marked(z):
                    return F(1+z, 64)*(1+x*z)
                def cost(relax):
                    def bump(i):
                        def rate(z):
                            return F(i+z+1+relax, 256)
                        return 1+sum(rate(z)*marked(z)/(1+p*marked(z)) for z in range(n))
                    base = prod(1+p*marked(z) for z in range(n))
                    return F(1, 2)**n*F(3, 4)*p**d*base*prod(map(bump, range(d)))
                assert cost(0) <= cost(1)
                count += 1
print(count, "area ceiling comparisons checked")
