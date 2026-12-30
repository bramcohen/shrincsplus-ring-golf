"""Check owner step and scan room at the full physical width."""

width = 12250
for k in range(2*width):
    assert k+1 < 2**32
    assert k == 2*(k//2) + (k % 2)
worst = 15 + 38*256 + 18
assert worst == 9761
assert 700000000 - 2*width*worst == 460855500
print("24500 increments, 460855500 steps left before charging children and setup")
