"""Exhaust the opening offsets, chain digits and selector words."""

for base in (0x104000, 0x800000-32):
    for i in (0, 8, 16, 20):
        assert 0x104000 <= ((base+i) & ~7) <= 0x800000-8
for base in (0x80000, 0x100000-56):
    for i in (24, 32, 40, 48, 52):
        assert 0x80000 <= ((base+i) & ~7) <= 0x100000-8
assert [x & ~7 for x in (0x1444, 0x144c)] == [0x1440, 0x1448]
words = {0x800000 + 24*(54*j+d) + i
         for j in range(21) for d in range(54) for i in (0, 8, 16)}
assert len(words) == 3402 and min(words) >= 0x104000 and max(words)+8 <= 0x810000
print("3402 mark words, 2 selectors, 18 boundary reads")
