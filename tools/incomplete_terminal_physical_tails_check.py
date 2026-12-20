"""Check last word active helpers and first word departures against guard tails."""
from itertools import product

count = 0
for w in (36, 40):
    for d in range(5):
        for guard in (False, True):
            if guard and (w != 40 or d != 4):
                continue
            for xs in product(range(2), repeat=46-w):
                end = min(4,d+1)
                free = xs[end:]
                if guard:
                    assert free == xs[-2:]
                else:
                    assert len(free) == 46-(w+end)
                assert xs[:end]+free == xs
                count += 1
print(count, "physical tails")
