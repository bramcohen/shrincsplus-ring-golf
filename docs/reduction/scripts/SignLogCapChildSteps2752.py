"""Check the orientation and consumed opposite-side length."""

for k in range(24500):
    j, side = divmod(k, 2)
    before = ((k+1)//2, k//2)
    assert before[side] == j and before[1-side] == j+side
    pair = ("other", "current") if side else ("current", "other")
    assert pair[side] == "current"
assert 24500*9761 == 239144500
print("24500 owner orientations and prefix lengths")
