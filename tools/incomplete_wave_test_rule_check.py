"""Check test weights, marker groups, and the set of eligible inner dates."""
count = 0
for b in (28, 32):
    for mask in range(16):
        for i in range(1, 5):
            if not mask >> (i-1) & 1:
                continue
            for inner in range(1 + (i < 4)):
                t = b+i
                for d in range(2+inner, 9-inner):
                    n = 1 + 2**(d-1-inner)
                    assert n == 2 + (2**d // (4 if inner else 2) - 1)
                    rate = 3 * 2**(d+1+max(-1, t-35))
                    assert rate == 3 * 2**(d+max(0, t-34))
                    assert not inner or t < b+4
                    count += 1
print(count, "selected test classes checked")
