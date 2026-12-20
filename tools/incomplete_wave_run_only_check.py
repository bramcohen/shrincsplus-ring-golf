"""Check that a fixed target determines the word used by a later ordinary run."""
count = 0
for b, c, d in ((28, 28, 0), (28, 32, 4), (32, 32, 0)):
    assert b+d <= c
    for x in range(1 << (46-b)):
        bits = format(x, f"0{46-b}b")
        assert bits[c-b:] == format(x % (1 << (46-c)), f"0{46-c}b")
        count += 1
print(count, "target suffixes checked")
