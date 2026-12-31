"""Check reconstruction at the radix boundary and full wire range."""

limit = 131 * 2**120
for x in (0, 1, 2**64-1, 2**64, limit-1, limit, 2**128-1):
    high, low = divmod(x, 2**64)
    assert low + high*2**64 == x
    assert (x < limit) == (high < 131*2**56)
assert limit < 2**128
print("7 limb boundaries")
