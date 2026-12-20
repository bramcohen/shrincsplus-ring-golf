"""Check loosening the first gap limit preserves an ordered sublist."""
from itertools import combinations


def prune(xs, gap):
    r = 0
    kept = []
    for i, (a, b) in enumerate(xs):
        if i+1 < len(xs) and xs[i+1][0] <= r+gap:
            continue
        kept.append((a, b))
        r = b
    return kept


def trail(xs, gap):
    l, r = -1, 0
    for a, b in xs:
        if not (l < a <= r+gap and r < b):
            return False
        l, r = r+gap, b
    return True


count = 0
for n in range(1, 8):
    for k in range(1, n+1):
        for left in combinations(range(n), k):
            for right in combinations(range(1, n+1), k):
                xs = list(zip(left, right))
                if any(a >= b for a, b in xs):
                    continue
                for g in range(n):
                    if trail(xs, g):
                        ys = prune(xs, g+1)
                        assert trail(ys, g+1) and ys[-1] == xs[-1]
                        count += 1
print(count, 'asymmetric side trails')
