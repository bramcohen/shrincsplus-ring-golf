"""Verify one step of the backward calculation for all relative positions."""
for turn in (0, 1):
    seen = set()
    for z in range(2049):
        y = (2*z + turn) % 2049
        assert y not in seen
        seen.add(y)
        assert (1025*(y-turn)) % 2049 == z
print(4098, "relative steps checked")
