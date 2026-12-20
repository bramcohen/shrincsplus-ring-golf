"""Enumerate grouped markers and compare to the integer grid at each tier."""
count = 0
for inner in (0, 1):
    for tier in range(2+inner, 9):
        first = inner * (1 << (tier-1))
        last = first + (1 << (tier-1-inner))
        grid = {(tier-1, x//2) if x in (first, last) else (tier, x)
                for x in range(first, last+1)}
        expected = set()
        for d in range(1+inner, tier+1):
            for x in range(1 << d):
                left, right = (2, 3) if inner else (0, 2)
                if not left << d <= 4*x <= right << d:
                    continue
                edge = 4*x in (left << d, right << d)
                if d+edge == tier:
                    expected.add((d, x))
        assert expected == grid
        assert len(grid) == 1 + 2**(tier-1-inner)
        count += len(grid)
print(count, "marker grid points checked")
