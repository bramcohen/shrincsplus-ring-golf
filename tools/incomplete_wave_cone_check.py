"""A later alternate band lies in the slot cone in either orientation."""
count = 0
for gap in range(4):
    for start in range(1 << gap, 2 << gap):
        for lag in range(14-gap):
            for y in (0, 1, 1 << lag):
                for rev in (False, True):
                    z = (start << lag) + ((1 << lag)-y if rev else y)
                    assert 1 << (gap+lag) <= z <= 2 << (gap+lag)
                    count += 1
print(count, "slot cone edges checked")
