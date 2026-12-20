"""At an inner zero-generation marker at most one turn avoids activation."""
count = 0
for origin in range(2049):
    for c in (0, 1):
        y = (2*origin+c) % 2049
        sibling = (2*origin+1-c) % 2049
        x = (sibling+(1025 if c else -1025)) % 2049
        for turn in (0, 1):
            live = (2*y+turn) % 2049
            other = (2*y+1-turn) % 2049
            for b in (0, 1):
                step = (2*x+b) % 2049
                silent = step not in (live, other) and (2*x+1-b) % 2049 != other
                if silent:
                    assert b == turn
                    count += 1
print(count, "forced silent turns checked")
