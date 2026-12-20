"""For single ordinary uses the snapshot is early enough and other prices are one."""
from fractions import Fraction

count = 0
for cut in (28, 32):
    for word in range(cut, 36, 4):
        for late in (False, True):
            if cut == word and late:
                continue
            assert cut+4*late <= word
            for spent in range(1, 5):
                unit = Fraction(1, 1 << spent)
                first = unit if word == 28 else 1
                last = unit if word == 32 else 1
                assert first * last == unit
                count += 1
print(count, "single ordinary prices checked")
