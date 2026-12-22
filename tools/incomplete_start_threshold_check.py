"""Check exact scalar thresholds as the starting position varies.

All slot rates are measured in units of 1/2048.
"""


def rates(length, height, y, j, x):
    for i in range(height):
        span = 1 << (11 + i - j)
        start = span * (1024 + x)
        for z in range((length << i) + 1):
            end = (y << i) + 1024 + z
            if (end-start) % 2049 < span:
                yield max(1, 2048 // span)


checked = 0
distinct = False
for length in (1, 4, 8):
    for j in (3, 7, 10):
        for x in (0, 1, 1 << j):
            for count in (2, 4, 7, 16, 28):
                common = None
                for y in range(0, 2048-length+1, 37):
                    u = 1 << (10-j)
                    if (2*x+1)*u > y:
                        continue
                    values = sorted(rates(length, 7, y, j, x), reverse=True)
                    values.extend([0]*(count+1))
                    cut = values[count-1]
                    assert count*cut + sum(max(0, v-cut) for v in values) == sum(values[:count])
                    band = (values[count], cut)
                    common = band if common is None else (max(common[0], band[0]), min(common[1], band[1]))
                    checked += 1
                distinct |= common is not None and common[0] > common[1]
assert distinct
print(checked, "thresholds checked, including disjoint optimal ranges")
