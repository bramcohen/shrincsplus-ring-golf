"""Compare bonuses before and after replacing the old-helper spot rates."""
from fractions import Fraction as F
from math import prod

count = 0
for p in (F(), F(1, 25), F(1, 5)):
    for n in range(7):
        for d in range(6):
            for power in range(4):
                def bonus(i, relaxed):
                    def term(z):
                        mark = F((1+z)**power, 128)
                        rate = F(1+i+z+relaxed, 128)
                        return rate*mark/(1+p*mark)
                    return 1+sum(map(term, range(n)))
                assert prod(bonus(i, 0) for i in range(d)) <= prod(bonus(i, 1) for i in range(d))
                count += 1
print(count, "tilted bonus comparisons checked")
