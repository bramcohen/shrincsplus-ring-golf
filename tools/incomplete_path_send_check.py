"""Check separation of a fresh comparison from retained rank words."""
from itertools import product

count = 0
for a in range(1, 45):
    for r in range(a+1, min(a+11, 44)+1):
        used = (a-1)//4+1
        if (r-1)//4 >= used:
            def digits(past, future):
                return [past]*used + [future]*(11-used)
            events = []
            for x, y, u, v in product(range(2), repeat=4):
                target, helper = digits(x, u), digits(y, v)
                events.append((target[used-1] == helper[used-1],
                               target[(r-1)//4] <= helper[(r-1)//4]))
            assert len(events)*sum(p and q for p, q in events) == (
                sum(p for p, q in events)*sum(q for p, q in events))
            count += 1
print(count, "fresh rank tests checked")
