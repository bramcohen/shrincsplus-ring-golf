"""Check first-spot removal and the outstanding latest-level condition."""
from itertools import permutations

count = 0
for n in range(1, 7):
    for xs in permutations(range(6), n):
        s = set(xs)
        z = xs[0]
        tail = s-{z}
        assert tail == set(xs[1:]) and tail | {z} == s and len(tail) == n-1
        for h in range(1, 4):
            if any(i//2+1 == h for i in s) and z//2+1 != h:
                assert any(i//2+1 == h for i in tail)
        count += 1
print(count, "head removals checked")
