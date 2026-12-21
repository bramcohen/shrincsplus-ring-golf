"""Check right-side interval reversal, reuse distances and follow multiplicities."""
from random import Random


def interval(j, x):
    half = 1 << (10-j)
    return max(0, (2*x-1)*half), min(2048, (2*x+1)*half)


def count(y, j, x, i, z):
    span = 1 << (11+i-j)
    offset = ((y << i) + 1024 + z - span*(1024+x)) % 2049
    return span // 2049 + int(offset < span % 2049)


for j in range(11):
    for x in range((1 << j)+1):
        left, right = interval(j, x)
        other = (1 << j)-x
        assert interval(j, other) == (2048-right, 2048-left)
        if j == 10:
            assert min(x, 1024-x) == min(other, 1024-other)

rng = Random(2754)
for _ in range(20000):
    length = rng.randint(1, 36)
    y = rng.randrange(2049-length)
    j = rng.randrange(11)
    i = rng.randrange(10)
    x = rng.randrange((1 << j)+1)
    z = rng.randrange((length << i)+1)
    assert count(y, j, x, i, z) == count(2048-y-length, j, (1 << j)-x, i, (length << i)-z)
print("2058 interval reflections and 20000 follow counts passed")


def replay(tiles, gap, stop, steps):
    states = {(-1, 0): 1}
    total = 0
    for _ in range(steps+1):
        following = {}
        for (lower, end), weight in states.items():
            if end == stop:
                total += weight
            for left, right, price in tiles:
                if lower < left <= end+gap and end < right <= stop:
                    key = (end+gap, right)
                    following[key] = following.get(key, 0) + weight*price
        states = following
    return total


positive = 0
for _ in range(100):
    stop = rng.randint(1, 64)
    gap = rng.randint(1, 8)
    minimum = rng.randrange(6, 11)
    direct, reflected = [], []
    for j in range(minimum, 11):
        for x in range((1 << j)+1):
            left, right = interval(j, x)
            if 2048-left <= stop:
                price = rng.randint(1, 50)
                direct.append((2048-right, 2048-left, price))
                reflected.append((*interval(j, (1 << j)-x), price))
    result = replay(direct, gap, stop, 9)
    positive += result > 0
    assert result == replay(reflected, gap, stop, 9)
assert positive > 20
print(f"100 side sums passed, {positive} positive")


def ceiling(length, y, j, x, height, cap, threshold):
    # All rates are integral after scaling by 2048.
    bill = cap*threshold
    for i in range(height):
        price = 1 << max(j-i, 0)
        if price > threshold:
            hits = sum(count(y, j, x, i, z) != 0 for z in range((length << i)+1))
            bill += hits*(price-threshold)
    return bill


for _ in range(2000):
    length = rng.randint(1, 8)
    y = rng.randrange(2049-length)
    j = rng.randrange(11)
    x = rng.randrange((1 << j)+1)
    args = rng.randrange(11), rng.randrange(29), rng.choice([0, 1, 2, 4, 8, 16, 32])
    assert ceiling(length, y, j, x, *args) == ceiling(
        length, 2048-y-length, j, (1 << j)-x, *args)
print("2000 reflected thresholds passed")
